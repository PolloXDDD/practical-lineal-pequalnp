import Search

/-!
Semantics of the six-coordinate streaming table. Indices are zero-based.
Rows are the six bits of an assignment from oldest to newest. Reading
a literal and closing a clause prepend to the accumulated lists.
-/
namespace Connect
open PrefixSAT

abbrev Row := Bool × Bool × Bool × Bool × Bool × Bool
abbrev Mask := Row → Bool
abbrev State := Mask × Mask

def slice (a : Assignment) (i : Nat) : Row :=
  (a i, a (i+1), a (i+2), a (i+3), a (i+4), a (i+5))

def col (r : Row) : Nat → Bool
  | 0 => r.1
  | 1 => r.2.1
  | 2 => r.2.2.1
  | 3 => r.2.2.2.1
  | 4 => r.2.2.2.2.1
  | _ + 5 => r.2.2.2.2.2

def prev (b : Bool) (r : Row) : Row :=
  (b, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1)

def feasible (i : Nat) (r : Row) (f : CNF) : Prop :=
  ∃ a, slice a i = r ∧ Models a f

/-- M alone represents completed clauses. M AND C represents the prefix
    ending with the partial clause. C alone has no such interpretation. -/
def valid (i : Nat) (f : CNF) (c : Clause) (s : State) : Prop :=
  ∀ r, (s.1 r = true ↔ feasible i r f) ∧
       ((s.1 r && s.2 r) = true ↔ feasible i r (c :: f))

def init : State := (fun _ => true, fun _ => false)
def add (s : State) (j : Nat) (p : Bool) : State :=
  (s.1, fun r => s.2 r || decide (col r j = p))
def close (s : State) : State := (fun r => s.1 r && s.2 r, fun _ => false)
def project (m : Mask) : Mask := fun r => m (prev false r) || m (prev true r)
def shift (s : State) : State :=
  (project s.1, project (fun r => s.1 r && s.2 r))

theorem andSpec (x y : Bool) : (x && y) = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> decide

theorem orSpec (x y : Bool) : (x || y) = true ↔ x = true ∨ y = true := by
  cases x <;> cases y <;> decide

theorem offset (i j : Nat) : i + j - i = j := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    rw [Nat.succ_add,Nat.succ_sub_succ]
    exact ih

theorem realize (i : Nat) (r : Row) : ∃ a, slice a i = r := by
  refine ⟨fun x => col r (x - i),?_⟩
  unfold slice
  dsimp only
  rw [Nat.sub_self,offset,offset,offset,offset,offset]
  rfl

theorem lookup {a : Assignment} {i j : Nat} {r : Row}
    (e : slice a i = r) (lt : j < 6) : a (i+j) = col r j := by
  subst r
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ j =>
            cases j with
            | zero => rfl
            | succ j => exact (Nat.not_lt_of_ge (Nat.le_add_left 6 j) lt).elim

theorem emptyClause (i : Nat) (r : Row) (f : CNF) :
    ¬ feasible i r ([] :: f) := by
  rintro ⟨a,_,h⟩
  obtain ⟨l,e,_⟩ := ((models_iff _ _ _).mp h).1
  cases e

theorem initial (i : Nat) : valid i [] [] init := by
  intro r
  constructor
  · constructor
    · intro _
      obtain ⟨a,h⟩ := realize i r
      exact ⟨a,h, fun _ he => nomatch he⟩
    · intro _
      rfl
  · exact ⟨(fun h => Bool.noConfusion h), fun h => (emptyClause i r [] h).elim⟩

theorem addValid {i j : Nat} {s : State} {f : CNF} {c : Clause}
    (h : valid i f c s) (lt : j < 6) (p : Bool) :
    valid i f ((i+j,p) :: c) (add s j p) := by
  intro r
  refine ⟨(h r).1,?_⟩
  constructor
  · intro hh
    obtain ⟨hm,hc⟩ := (andSpec _ _).mp hh
    rcases (orSpec _ _).mp hc with old | lit
    · obtain ⟨a,ha,hs⟩ := (h r).2.mp ((andSpec _ _).mpr ⟨hm,old⟩)
      obtain ⟨hc,hf⟩ := (models_iff _ _ _).mp hs
      exact ⟨a,ha,(models_iff _ _ _).mpr ⟨(clause_iff _ _ _).mpr (.inr hc),hf⟩⟩
    · obtain ⟨a,ha,hf⟩ := (h r).1.mp hm
      have hr : col r j = p := of_decide_eq_true lit
      exact ⟨a,ha,(models_iff _ _ _).mpr
        ⟨(clause_iff _ _ _).mpr (.inl ((lookup ha lt).trans hr)),hf⟩⟩
  · rintro ⟨a,ha,hs⟩
    obtain ⟨hc,hf⟩ := (models_iff _ _ _).mp hs
    refine (andSpec _ _).mpr ⟨(h r).1.mpr ⟨a,ha,hf⟩, (orSpec _ _).mpr ?_⟩
    rcases (clause_iff _ _ _).mp hc with he | hold
    · exact Or.inr (decide_eq_true ((lookup ha lt).symm.trans he))
    · have both := (h r).2.mpr ⟨a,ha,(models_iff _ _ _).mpr ⟨hold,hf⟩⟩
      exact Or.inl ((andSpec _ _).mp both).2

theorem closeValid {i : Nat} {s : State} {f : CNF} {c : Clause}
    (h : valid i f c s) : valid i (c :: f) [] (close s) := by
  intro r
  refine ⟨(h r).2,?_⟩
  constructor
  · intro e
    exact Bool.noConfusion ((andSpec _ _).mp e).2
  · intro e
    exact (emptyClause _ _ _ e).elim

theorem writeAway {a : Assignment} {k : Nat} {f : CNF}
    (range : InRange k f) (h : Models a f) (v : Bool) : Models (write a k v) f := by
  intro c hc
  obtain ⟨l,hl,e⟩ := h c hc
  refine ⟨l,hl,?_⟩
  rw [write,ite_eq_right (Nat.ne_of_lt (range _ hc _ hl))]
  exact e

theorem slideRow (a : Assignment) (i : Nat) (v : Bool) :
    slice (write a (i+6) v) (i+1) =
      (a (i+1),a (i+2),a (i+3),a (i+4),a (i+5),v) := by
  have before : ∀ j : Nat, j < 6 → write a (i+6) v (i+j) = a (i+j) := by
    intro j hj
    rw [write,ite_eq_right (Nat.ne_of_lt (Nat.add_lt_add_left hj i))]
  unfold slice
  rw [before 1 (by decide)]
  change (_,write a (i+6) v (i+2),write a (i+6) v (i+3),write a (i+6) v (i+4),
    write a (i+6) v (i+5),write a (i+6) v (i+6)) = _
  rw [before 2 (by decide),before 3 (by decide),before 4 (by decide),before 5 (by decide),
    write,ite_eq_left rfl]

theorem projected {i : Nat} {f : CNF} (range : InRange (i+6) f) (r : Row) :
    feasible (i+1) r f ↔ ∃ b, feasible i (prev b r) f := by
  constructor
  · rintro ⟨a,eq,ha⟩
    subst r
    exact ⟨a i,a,rfl,ha⟩
  · rintro ⟨b,a,eq,ha⟩
    refine ⟨write a (i+6) r.2.2.2.2.2, ?_,writeAway range ha _⟩
    rw [slideRow]
    exact congrArg (fun s : Row =>
      (s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2,r.2.2.2.2.2)) eq

theorem projectSpec {i : Nat} {f : CNF} (range : InRange (i+6) f) {m : Mask}
    (h : ∀ r, m r = true ↔ feasible i r f) (r : Row) :
    project m r = true ↔ feasible (i+1) r f := by
  refine Iff.trans (orSpec _ _) (Iff.trans ?_ (projected range r).symm)
  constructor
  · rintro (e|e)
    · exact ⟨false,(h _).mp e⟩
    · exact ⟨true,(h _).mp e⟩
  · rintro ⟨b,hb⟩
    cases b with
    | false => exact .inl ((h _).mpr hb)
    | true => exact .inr ((h _).mpr hb)

theorem shiftValid {i : Nat} {f : CNF} {c : Clause} {s : State}
    (range : InRange (i+6) (c :: f)) (h : valid i f c s) :
    valid (i+1) f c (shift s) := by
  intro r
  have rf : InRange (i+6) f := fun _ hx => range _ (List.mem_cons_of_mem _ hx)
  have model := projectSpec rf (fun z => (h z).1) r
  have hit := projectSpec range (m := fun z => s.1 z && s.2 z) (fun z => (h z).2) r
  refine ⟨model,?_⟩
  constructor
  · exact fun e => hit.mp ((andSpec _ _).mp e).2
  · intro e
    obtain ⟨a,ha,both⟩ := e
    have hf := ((models_iff _ _ _).mp both).2
    exact (andSpec _ _).mpr ⟨model.mpr ⟨a,ha,hf⟩,hit.mpr ⟨a,ha,both⟩⟩

theorem decision {i : Nat} {f : CNF} {s : State} (h : valid i f [] s) :
    (∃ r, s.1 r = true) ↔ Satisfiable f := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨a,_,ha⟩ := (h r).1.mp hr
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨slice a i,(h _).1.mpr ⟨a,rfl,ha⟩⟩

/-- Abstract actions for any accepted sequence. The bound on each input
    offset is the only premise. There is no restriction on clause widths
    or on how often the window advances. -/
inductive Trace : Nat → CNF → Clause → State → Prop where
  | start (i : Nat) : Trace i [] [] init
  | next {i j f c s} (h : Trace i f c s) (lt : j < 6) (p : Bool) :
      Trace i f ((i+j,p) :: c) (add s j p)
  | endClause {i f c s} (h : Trace i f c s) :
      Trace i (c :: f) [] (close s)
  | advance {i f c s} (h : Trace i f c s) : Trace (i+1) f c (shift s)

theorem traceRange {i f c s} (h : Trace i f c s) : InRange (i+6) (c :: f) := by
  induction h with
  | start i =>
    intro z hz l hl
    rcases mem_head_or_tail hz with e | t
    · subst z
      cases hl
    · cases t
  | @next i j f c s h lt p ih =>
    intro z hz l hl
    rcases mem_head_or_tail hz with e | t
    · subst z
      rcases mem_head_or_tail hl with e | t
      · subst l
        exact Nat.add_lt_add_left lt i
      · exact ih _ List.mem_cons_self _ t
    · exact ih _ (List.mem_cons_of_mem _ t) _ hl
  | endClause _ ih =>
    intro z hz l hl
    rcases mem_head_or_tail hz with e | t
    · subst z
      cases hl
    · exact ih _ t _ hl
  | advance _ ih =>
    exact fun _ hz _ hl => Nat.lt_succ_of_lt (ih _ hz _ hl)

theorem traceValid {i f c s} (h : Trace i f c s) : valid i f c s := by
  induction h with
  | start i => exact initial i
  | next _ lt p ih => exact addValid ih lt p
  | endClause _ ih => exact closeValid ih
  | advance h ih => exact shiftValid (traceRange h) ih

theorem traceDecision {i f s} (h : Trace i f [] s) :
    (∃ r, s.1 r = true) ↔ Satisfiable f :=
  decision (traceValid h)

theorem traceNo {i f s} (h : Trace i f [] s) :
    (∀ r, s.1 r = false) ↔ ¬ Satisfiable f := by
  constructor
  · intro hz hs
    obtain ⟨r,hr⟩ := (traceDecision h).mpr hs
    exact Bool.noConfusion ((hz r).symm.trans hr)
  · intro hn r
    cases e : s.1 r with
    | false => rfl
    | true => exact (hn ((traceDecision h).mp ⟨r,e⟩)).elim

/-! Arithmetic consequences of the charged paths. The path decomposition
itself is a separate correspondence with listing.txt. -/

theorem cancelCost {a b x : Nat} (h : a + x ≤ b + x) : a ≤ b := by
  induction x with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

theorem times (a b c : Nat) : a * (b * c) = (a * b) * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ b c,Nat.mul_add,ih,Nat.mul_succ]

/-- Ordinary 1..6 stream above the size cutoff, with no empty clause.
    J counts jumps after eight body literals. -/
theorem sixCost {n T L C J : Nat} (size : 84 ≤ L + C)
    (loops : C + 8 * J ≤ L) (cost : T + L ≤ 2*n + 50 + J) : T ≤ 2*n + 10 := by
  have pay : 40 + J ≤ L := by
    have cp := Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right J (by decide : 2 ≤ 8)) C) loops
    apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
    rw [Nat.mul_add,Nat.two_mul L]
    have t := Nat.add_le_add_right (Nat.le_trans (by decide : 80 ≤ 84) size) (2*J)
    rw [Nat.add_assoc] at t
    exact Nat.le_trans t (Nat.add_le_add_left cp L)
  apply cancelCost (x:=L)
  have t := Nat.add_le_add_left pay (2*n+10)
  rw [← Nat.add_assoc,Nat.add_assoc (2*n)] at t
  exact Nat.le_trans cost t

/-- Startup at most 48, exit at most 3, each projection at most 49,
    each encoding change 4. E, the rebate for long-ending clauses,
    may be dropped. -/
theorem denseCost {n T L J S X : Nat} (dense : 47 + 56*S + 5*X ≤ L)
    (loops : 8 * J ≤ L) (cost : T + L ≤ 2*n + 51 + 49*S + 4*X + J) :
    T ≤ 2*n + 10 := by
  have pay : 41 + 49*S + 4*X + J ≤ L := by
    have a : 8 * (41 + 49*S + 4*X) ≤ 7 * L := by
      apply Nat.le_trans _ (Nat.mul_le_mul_left 7 dense)
      rw [Nat.mul_add,Nat.mul_add 8 41,times 8 49,times 8 4,
        Nat.mul_add 7,Nat.mul_add 7 47,times 7 56,times 7 5]
      exact Nat.add_le_add (Nat.add_le_add (by decide) (Nat.le_refl (392*S)))
        (Nat.mul_le_mul_right X (by decide : 32 ≤ 35))
    apply Nat.le_of_mul_le_mul_left (c:=8) _ (by decide)
    rw [Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add a loops) (Nat.le_of_eq (Nat.succ_mul 7 L).symm)
  apply cancelCost (x:=L)
  have t := Nat.add_le_add_left pay (2*n+10)
  rw [← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,Nat.add_assoc (2*n) 10 41] at t
  exact Nat.le_trans cost t

/-- k = 6 + h names, hence h shifts and 86 + 80h literal occurrences.
    At most five gates can straddle the encoding boundary. -/
theorem majorityDensity {h X : Nat} (bound : X = 0 ∨ (82 ≤ h ∧ X ≤ 400)) :
    47 + 56*h + 5*X ≤ 86 + 80*h := by
  have small : 5*X ≤ 39 + 24*h := by
    rcases bound with e | ⟨big,few⟩
    · subst X
      exact Nat.zero_le _
    · exact Nat.le_trans (Nat.mul_le_mul_left 5 few)
        (Nat.le_trans (by decide : 2000 ≤ 39+24*82)
          (Nat.add_le_add_left (Nat.mul_le_mul_left 24 big) 39))
  have hh : 80*h = 56*h + 24*h := by
    rw [Nat.mul_comm 80 h]
    change h * (56+24) = _
    rw [Nat.mul_add,Nat.mul_comm h 56,Nat.mul_comm h 24]
  have t := Nat.add_le_add_left small (47+56*h)
  rw [← Nat.add_assoc,Nat.add_right_comm 47 (56*h) 39,Nat.add_assoc (47+39)] at t
  rw [hh]
  exact t


/-!
Projection network. For each target bit follow *all* sources through
shifts, ORs and fixed AND masks. The auxiliary list version computes
symbolic dependencies. Its interpretation holds for arbitrary input words.
-/

def mergeHalves {α : Type} (z : α) (op : α → α → α) (m : Nat → α) (j : Nat) : α :=
  if j < 32 then op (m j) (m (j+32)) else z

def spread {α : Type} (z : α) (op : α → α → α) (m : Nat → α) (d j : Nat) : α :=
  if j / d % 2 = 0 then op (m j) (if j < d then z else m (j-d)) else z

def duplicate {α : Type} (z : α) (op : α → α → α) (m : Nat → α) (j : Nat) : α :=
  op (m j) (if j < 1 then z else m (j-1))

def net {α : Type} (z : α) (op : α → α → α) (m : Nat → α) : Nat → α :=
  let u := mergeHalves z op m
  let v := spread z op u 16
  let w := spread z op v 8
  let x := spread z op w 4
  let y := spread z op x 2
  let a := spread z op y 1
  duplicate z op a

abbrev Bits := Nat → Bool
abbrev Sources := Nat → List Nat
def origins : Sources := fun j => [j]
def eval (m : Bits) : List Nat → Bool
  | [] => false
  | i :: t => m i || eval m t

theorem orTail (a : Bool) : (a || false) = a := by cases a <;> rfl
theorem evalAppend (m : Bits) (xs ys : List Nat) :
    eval m (xs ++ ys) = (eval m xs || eval m ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (m x || eval m (xs ++ ys)) = ((m x || eval m xs) || eval m ys)
    rw [ih]
    cases m x <;> rfl

def Match (m : Bits) (l : Sources) (b : Bits) := ∀ i, eval m (l i) = b i

theorem mergeMatch (m : Bits) :
    Match m (mergeHalves [] List.append origins) (mergeHalves false Bool.or m) := by
  intro i
  unfold mergeHalves
  by_cases h : i < 32
  · rw [ite_eq_left h,ite_eq_left h]
    change (m i || (m (i+32) || false)) = _
    rw [orTail]
  · rw [ite_eq_right h,ite_eq_right h]
    rfl

theorem spreadMatch {m b : Bits} {l : Sources} (h : Match m l b) (d : Nat) :
    Match m (spread [] List.append l d) (spread false Bool.or b d) := by
  intro i
  unfold spread
  by_cases e : i / d % 2 = 0
  · rw [ite_eq_left e,ite_eq_left e]
    change eval m (l i ++ (if i < d then [] else l (i-d))) = _
    rw [evalAppend,h i]
    by_cases lt : i < d
    · rw [ite_eq_left lt,ite_eq_left lt]
      rfl
    · rw [ite_eq_right lt,ite_eq_right lt,h]
  · rw [ite_eq_right e,ite_eq_right e]
    rfl

theorem networkMatch (m : Bits) :
    Match m (net [] List.append origins) (net false Bool.or m) := by
  have h := spreadMatch (spreadMatch (spreadMatch
    (spreadMatch (spreadMatch (mergeMatch m) 16) 8) 4) 2) 1
  intro i
  have ext : ∀ {l : Sources} {b : Bits}, Match m l b →
      Match m (duplicate [] List.append l) (duplicate false Bool.or b) := by
    intro l b hm j
    unfold duplicate
    change eval m (l j ++ (if j < 1 then [] else l (j-1))) = _
    rw [evalAppend,hm]
    by_cases lt : j < 1
    · rw [ite_eq_left lt,ite_eq_left lt]
      rfl
    · rw [ite_eq_right lt,ite_eq_right lt,hm]
  exact ext h i

def rightSources (j : Nat) := net [] List.append origins j = [j/2, j/2+32]
def allSources : Nat → Bool
  | 0 => true
  | j+1 => allSources j && decide (net [] List.append origins j = [j/2, j/2+32])

theorem allSpec {n j : Nat} (h : allSources n = true) (lt : j < n) :
    rightSources j := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    have pair := (andSpec _ _).mp h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with smaller | e
    · exact ih pair.1 smaller
    · subst j
      unfold rightSources
      exact of_decide_eq_true pair.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem all64 : allSources 64 = true := by decide +kernel

theorem projectBits (m : Bits) {j : Nat} (lt : j < 64) :
    net false Bool.or m j = (m (j/2) || m (j/2+32)) := by
  have src := allSpec all64 lt
  unfold rightSources at src
  rw [← networkMatch m j,src]
  change (m (j/2) || (m (j/2+32) || false)) = _
  rw [orTail]

def dig (b : Bool) := if b then 1 else 0
def rowCode (r : Row) : Nat :=
  32*dig r.1 + 16*dig r.2.1 + 8*dig r.2.2.1 + 4*dig r.2.2.2.1 +
    2*dig r.2.2.2.2.1 + dig r.2.2.2.2.2

set_option maxHeartbeats 2000000 in
theorem rowFacts (r : Row) :
    rowCode r < 64 ∧ rowCode r / 2 = rowCode (prev false r) ∧
    rowCode r / 2 + 32 = rowCode (prev true r) := by
  rcases r with ⟨a,b,c,d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

def Packs (m : Bits) (b : Mask) := ∀ r, m (rowCode r) = b r

theorem networkProjection {m : Bits} {b : Mask} (p : Packs m b) :
    Packs (net false Bool.or m) (project b) := by
  intro r
  obtain ⟨lt,hf,ht⟩ := rowFacts r
  rw [projectBits m lt,ht,hf,p,p]
  rfl

set_option maxHeartbeats 2000000 in
theorem colBits (r : Row) :
    decide ((rowCode r) / 2^5 % 2 = 1) = col r 0 ∧ decide ((rowCode r) / 2^4 % 2 = 1) = col r 1 ∧
    decide ((rowCode r) / 2^3 % 2 = 1) = col r 2 ∧ decide ((rowCode r) / 2^2 % 2 = 1) = col r 3 ∧
    decide ((rowCode r) / 2^1 % 2 = 1) = col r 4 ∧ decide ((rowCode r) / 2^0 % 2 = 1) = col r 5 := by
  rcases r with ⟨a,b,c,d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

def decodeBit (n p : Nat) := decide (n / 2^p % 2 = 1)
def decodeRow (n : Nat) : Row :=
  (decodeBit n 5,decodeBit n 4,decodeBit n 3,decodeBit n 2,decodeBit n 1,decodeBit n 0)

def allCodes : Nat → Bool
  | 0 => true
  | n+1 => allCodes n && decide (rowCode (decodeRow n) = n)

theorem codeCheck {n j : Nat} (h : allCodes n = true) (lt : j < n) :
    rowCode (decodeRow j) = j := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    have pair := (andSpec _ _).mp h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with smaller | e
    · exact ih pair.1 smaller
    · subst j
      exact of_decide_eq_true pair.2

set_option maxRecDepth 10000 in
theorem packedAnswer {i f s} (h : Trace i f [] s) {m : Bits} (pm : Packs m s.1) :
    (∃ j, j < 64 ∧ m j = true) ↔ Satisfiable f := by
  refine Iff.trans ?_ (traceDecision h)
  constructor
  · rintro ⟨j,lt,e⟩
    refine ⟨decodeRow j,?_⟩
    rw [← pm,codeCheck (by decide +kernel : allCodes 64 = true) lt,e]
  · rintro ⟨r,e⟩
    exact ⟨rowCode r,(rowFacts r).1,(pm r).trans e⟩

theorem packedShift {m c : Bits} {s : State} (pm : Packs m s.1) (pc : Packs c s.2) :
    Packs (net false Bool.or m) (shift s).1 ∧
    Packs (net false Bool.or (fun j => m j && c j)) (shift s).2 := by
  refine ⟨networkProjection pm,networkProjection (b:=fun r => s.1 r && s.2 r) ?_⟩
  intro r
  dsimp only
  rw [pm,pc]

/-- The sum coordinate of a two-point Hadamard transform followed
    immediately by a nonzero test. Both input entries are bits. -/
def rethreshold (p : Nat) (a b : Bool) := decide (0 < (dig a + dig b) % p)

theorem sum128 (a b : Bool) : rethreshold 128 a b = (a || b) := by
  cases a <;> cases b <;> decide

theorem sumThree (a b : Bool) : rethreshold 3 a b = (a || b) := by
  cases a <;> cases b <;> decide

def modProject (p : Nat) (m : Mask) (r : Row) :=
  rethreshold p (m (prev false r)) (m (prev true r))

theorem modTransfer (p : Nat) (ok : ∀ u v, rethreshold p u v = (u || v))
    {i f c s} (range : InRange (i+6) (c :: f)) (h : valid i f c s) :
    valid (i+1) f c (modProject p s.1,modProject p (fun r => s.1 r && s.2 r)) := by
  intro r
  dsimp only [modProject]
  rw [ok,ok]
  exact shiftValid range h r

theorem mod128Shift {i f c s} (h : Trace i f c s) :
    valid (i+1) f c (modProject 128 s.1,modProject 128 (fun r => s.1 r && s.2 r)) :=
  modTransfer 128 sum128 (traceRange h) (traceValid h)

end Connect
#print axioms Connect.mod128Shift
#print axioms Connect.packedAnswer
#print axioms Connect.packedShift
#print axioms Connect.networkProjection
#print axioms Connect.colBits
#print axioms Connect.projectBits
#print axioms Connect.traceDecision
#print axioms Connect.traceNo
#print axioms Connect.sixCost
#print axioms Connect.denseCost
#print axioms Connect.majorityDensity
