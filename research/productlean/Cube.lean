import Product

/-! Finite differences on the Boolean subcubes of single positive rows. -/
namespace Transversal
open PrefixSAT

/-- The residue classes 0, 1, 2. -/
inductive F3 where
  | z | o | t
open F3

def plus : F3 → F3 → F3
  | z => fun x => x
  | o => fun x => match x with
    | z => o
    | o => t
    | t => z
  | t => fun x => match x with
    | z => t
    | o => z
    | t => o

def minus (a b : F3) : F3 := plus a (plus b b)

theorem cancel (a : F3) : minus a a = z := by cases a <;> rfl
theorem plus0 (a : F3) : plus a z = a := by cases a <;> rfl
theorem minus0 (a : F3) : minus a z = a := by cases a <;> rfl
theorem restore (a b : F3) : plus b (minus a b) = a := by cases a <;> cases b <;> rfl

theorem exchange (a b c d : F3) :
    plus (plus a b) (plus c d) = plus (plus a c) (plus b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem difference (a b c d : F3) :
    minus (plus a b) (plus c d) = plus (minus a c) (minus b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

abbrev Val := Row → F3

def subrow (s r : Row) := ∀ x ∈ s, x ∈ r

theorem subEmpty (r : Row) : subrow [] r := fun _ h => nomatch h

theorem subSkip {s r : Row} {x : Nat} (h : subrow s r) : subrow s (x :: r) :=
  fun _ e => List.mem_cons_of_mem _ (h _ e)

theorem subHead {s r : Row} {x : Nat} (h : subrow s r) : subrow (x :: s) (x :: r) := by
  intro i hi
  rcases mem_head_or_tail hi with e|b
  · subst i
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h _ b)

/-- Signed sum of the values on a subcube, constant term taken positively. -/
def delta : Val → Row → F3
  | p, [] => p []
  | p, x :: xs => minus (delta p xs) (delta (fun s => p (x :: s)) xs)

theorem deltaAdd (p q : Val) (r : Row) :
    delta (fun s => plus (p s) (q s)) r = plus (delta p r) (delta q r) := by
  induction r generalizing p q with
  | nil => rfl
  | cons x xs ih =>
    rw [delta,ih,ih (fun s => p (x :: s)) (fun s => q (x :: s)),difference]
    rfl

theorem deltaConst {p : Val} {r : Row} {a : F3}
    (h : ∀ s, subrow s r → p s = a) (ne : r ≠ []) : delta p r = z := by
  induction r generalizing p with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    rw [delta]
    have u : ∀ s, subrow s xs → p s = a := fun s hs => h s (subSkip hs)
    have v : ∀ s, subrow s xs → p (x :: s) = a := fun s hs => h _ (subHead hs)
    by_cases e : xs = []
    · subst xs
      rw [delta,delta]
      change minus (p []) (p [x]) = z
      rw [u [] (subEmpty _),v [] (subEmpty _),cancel]
    · rw [ih u e,ih (p := fun s => p (x :: s)) v e]
      rfl

theorem deltaFlat {p : Val} {r : Row} {a : F3}
    (h : ∀ s, subrow s r → s ≠ [] → p s = a) (ne : r ≠ []) :
    delta p r = minus (p []) a := by
  induction r generalizing p with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    rw [delta]
    have u : ∀ s, subrow s xs → s ≠ [] → p s = a := fun s hs => h s (subSkip hs)
    have v : ∀ s, subrow s xs → p (x :: s) = a :=
      fun s hs => h _ (subHead hs) (fun e => nomatch e)
    by_cases e : xs = []
    · subst xs
      exact congrArg (minus (p [])) (v [] (subEmpty _))
    · rw [ih u e,deltaConst (p := fun s => p (x :: s)) v e,minus0]

def total (p : Val) : Rows → F3
  | [] => z
  | r :: rs => plus (delta p r) (total p rs)

theorem totalAdd (p q : Val) (rs : Rows) :
    total (fun s => plus (p s) (q s)) rs = plus (total p rs) (total q rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [total,deltaAdd,ih,exchange]; rfl

def low (gs : Rows) (p : Val) := ∀ r ∈ gs, delta p r = z

theorem totalZero {p : Val} {gs : Rows} (h : low gs p) : total p gs = z := by
  induction gs with
  | nil => rfl
  | cons r rs ih =>
    rw [total,h _ List.mem_cons_self,ih (fun _ e => h _ (List.mem_cons_of_mem _ e))]
    rfl

/-- On a nonempty support inside a row, adding back the top difference
recovers the origin. The sum of row differences is the origin. -/
def good (gs : Rows) (p : Val) :=
  (∀ r ∈ gs, ∀ s, subrow s r → s ≠ [] → plus (p s) (delta p r) = p []) ∧
  total p gs = p []

theorem goodAdd {gs : Rows} {p q : Val} (hp : good gs p) (hq : good gs q) :
    good gs (fun s => plus (p s) (q s)) := by
  constructor
  · intro r hr s hs ne
    rw [deltaAdd,exchange,hp.1 _ hr _ hs ne,hq.1 _ hr _ hs ne]
  · rw [totalAdd,hp.2,hq.2]

theorem goodVanish {gs : Rows} {p : Val} (hp : good gs p) (l : low gs p) :
    p [] = z ∧ ∀ r ∈ gs, ∀ s, subrow s r → p s = z := by
  have h := hp.2.symm.trans (totalZero l)
  refine ⟨h,?_⟩
  intro r hr s hs
  by_cases e : s = []
  · subst s
    exact h
  · have u := hp.1 _ hr _ hs e
    rw [l _ hr,plus0,h] at u
    exact u

theorem deltaZero {p : Val} {r : Row} (h : ∀ s, subrow s r → p s = z) : delta p r = z := by
  by_cases e : r = []
  · subst r
    exact h _ (subEmpty _)
  · exact deltaConst h e

theorem goodZero {gs : Rows} {p : Val} (h0 : p [] = z)
    (h : ∀ r ∈ gs, ∀ s, subrow s r → p s = z) : good gs p := by
  have l : low gs p := fun _ hr => deltaZero (h _ hr)
  refine ⟨?_,(totalZero l).trans h0.symm⟩
  intro r hr s hs _
  rw [h _ hr _ hs,l _ hr,h0]
  rfl

/-- The function equal to 1 exactly when the clause is violated. -/
def violation : Clause → Val
  | [], _ => o
  | l :: c, s => if chosen s l.1 = l.2 then z else violation c s

theorem satisfied {c : Clause} {s : Row} (h : ClauseHolds (chosen s) c) :
    violation c s = z := by
  induction c with
  | nil =>
    obtain ⟨_,h,_⟩ := h
    cases h
  | cons l c ih =>
    rw [violation]
    by_cases e : chosen s l.1 = l.2
    · rw [ite_eq_left e]
    · rw [ite_eq_right e]
      exact ih (((clause_iff _ _ _).mp h).resolve_left e)

theorem unsatisfied {c : Clause} {s : Row} (h : ¬ ClauseHolds (chosen s) c) :
    violation c s = o := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have e : chosen s l.1 ≠ l.2 := fun e => h ((clause_iff _ _ _).mpr (.inl e))
    rw [violation,ite_eq_right e]
    exact ih (fun t => h ((clause_iff _ _ _).mpr (.inr t)))

def apart (a b : Row) := ∀ x ∈ a, x ∉ b

theorem apartSymm {a b : Row} (h : apart a b) : apart b a :=
  fun x hx hb => h x hb hx

theorem posApart {r s : Row} (h : apart r s) : violation (clause true r) s = o := by
  apply unsatisfied
  intro c
  obtain ⟨i,hi,e⟩ := (holds _ _ _).mp c
  rw [chosenOff (h i hi)] at e
  cases e

theorem selfFlat {s r : Row} (hs : subrow s r) (ne : s ≠ []) :
    violation (clause true r) s = z := by
  apply satisfied
  apply (holds _ _ _).mpr
  cases s with
  | nil => exact (ne rfl).elim
  | cons x xs => exact ⟨x,hs x List.mem_cons_self,chosenOn List.mem_cons_self⟩

theorem onDiagonal {r : Row} (ne : r ≠ []) : delta (violation (clause true r)) r = o := by
  rw [deltaFlat (a := z) (fun _ h n => selfFlat h n) ne,minus0]
  exact posApart (fun _ _ b => nomatch b)

theorem offDiagonal {r u : Row} (dj : apart r u) (ne : u ≠ []) :
    delta (violation (clause true r)) u = z :=
  deltaConst (a := o) (fun _ h => posApart (fun x hx e => dj x hx (h x e))) ne

def inhabitedRows (gs : Rows) := ∀ r ∈ gs, r ≠ []

theorem rowCases {gs : Rows} {r u : Row} (dj : disjoint gs)
    (hr : r ∈ gs) (hu : u ∈ gs) : r = u ∨ apart r u := by
  induction gs with
  | nil => cases hr
  | cons v vs ih =>
    rcases mem_head_or_tail hr with e|h <;> rcases mem_head_or_tail hu with f|k
    · exact .inl (e.trans f.symm)
    · subst r
      exact .inr (fun x hx => dj.1 x hx u k)
    · subst u
      exact .inr (apartSymm (fun x hx => dj.1 x hx r h))
    · exact ih dj.2 h k

theorem posTotal {gs : Rows} {r : Row} (dj : disjoint gs) (inh : inhabitedRows gs)
    (hr : r ∈ gs) : total (violation (clause true r)) gs = o := by
  induction gs with
  | nil => cases hr
  | cons u us ih =>
    have inc : inhabitedRows us := fun _ e => inh _ (List.mem_cons_of_mem _ e)
    rw [total]
    rcases mem_head_or_tail hr with e|h
    · subst r
      have l : low us (violation (clause true u)) :=
        fun v hv => offDiagonal (fun x hx => dj.1 x hx v hv) (inc _ hv)
      rw [onDiagonal (inh _ List.mem_cons_self),totalZero l]
      rfl
    · have ap : apart r u := apartSymm (fun x hx => dj.1 x hx r h)
      rw [offDiagonal ap (inh _ List.mem_cons_self),ih dj.2 inc h]
      rfl

theorem goodPositive {gs : Rows} {r : Row} (dj : disjoint gs) (inh : inhabitedRows gs)
    (hr : r ∈ gs) : good gs (violation (clause true r)) := by
  have empty : violation (clause true r) [] = o := posApart (fun _ _ h => nomatch h)
  refine ⟨?_,(posTotal dj inh hr).trans empty.symm⟩
  intro u hu s hs ne
  rw [empty]
  rcases rowCases dj hr hu with e|h
  · subst u
    rw [selfFlat hs ne,onDiagonal (inh _ hr)]
    rfl
  · have ap : apart r s := fun x hx hx' => h x hx (hs x hx')
    rw [posApart ap,offDiagonal h (inh _ hu)]
    rfl

theorem onEveryRow {gs : Rows} {t r : Row} (ht : t ∈ choices gs) (hr : r ∈ gs) :
    ∃ x ∈ r, x ∈ t := by
  induction gs generalizing t with
  | nil => cases hr
  | cons u us ih =>
    obtain ⟨x,hx,v,hv,rfl⟩ := fromCross ht
    rcases mem_head_or_tail hr with e|h
    · subst r
      exact ⟨x,hx,List.mem_cons_self⟩
    · obtain ⟨y,hy,h'⟩ := ih hv h
      exact ⟨y,hy,List.mem_cons_of_mem _ h'⟩

theorem negCube {u v : Row} {rs : Rows} {t : Row}
    (dj : disjoint (u :: v :: rs)) (ht : t ∈ choices (u :: v :: rs))
    {r : Row} (hr : r ∈ u :: v :: rs) {s : Row} (hs : subrow s r) :
    violation (clause false t) s = z := by
  apply satisfied
  apply (holds _ _ _).mpr
  rcases mem_head_or_tail hr with e|h
  · subst r
    obtain ⟨y,hy,h'⟩ := onEveryRow (r := v) ht (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨y,h',chosenOff (fun k => dj.1 _ (hs _ k) _ List.mem_cons_self hy)⟩
  · obtain ⟨x,hx,h'⟩ := onEveryRow (r := u) ht List.mem_cons_self
    exact ⟨x,h',chosenOff (fun k => dj.1 _ hx _ h (hs _ k))⟩

theorem goodNegative {u v : Row} {rs : Rows} {t : Row}
    (dj : disjoint (u :: v :: rs)) (ht : t ∈ choices (u :: v :: rs)) :
    good (u :: v :: rs) (violation (clause false t)) :=
  goodZero (negCube dj ht List.mem_cons_self (subEmpty _))
    (fun _ hr _ hs => negCube dj ht hr hs)

theorem fromPos {c : Clause} {gs : Rows} (h : c ∈ positive gs) :
    ∃ r ∈ gs, c = clause true r := by
  induction gs with
  | nil => cases h
  | cons u us ih =>
    rcases mem_head_or_tail h with e|b
    · exact ⟨u,List.mem_cons_self,e⟩
    · obtain ⟨r,hr,k⟩ := ih b
      exact ⟨r,List.mem_cons_of_mem _ hr,k⟩

theorem fromNeg {c : Clause} {ts : Rows} (h : c ∈ negative (fun _ => true) ts) :
    ∃ t ∈ ts, c = clause false t := by
  induction ts with
  | nil => cases h
  | cons u us ih =>
    change c ∈ clause false u :: negative (fun _ => true) us at h
    rcases mem_head_or_tail h with e|b
    · exact ⟨u,List.mem_cons_self,e⟩
    · obtain ⟨r,hr,k⟩ := ih b
      exact ⟨r,List.mem_cons_of_mem _ hr,k⟩

/-- Derivation on values over finite Boolean supports. The lift rule permits
any pointwise zero-preserving operation on a line of zero row differences. -/
inductive Derive (gs : Rows) : Val → Prop where
  | input (c : Clause) (h : c ∈ formula gs (fun _ => true)) : Derive gs (violation c)
  | zero (p : Val) (zv : ∀ s, p s = z) : Derive gs p
  | add {p q : Val} (a : Derive gs p) (b : Derive gs q) :
      Derive gs (fun s => plus (p s) (q s))
  | lift {p q : Val} (a : Derive gs p) (l : low gs p)
      (h : ∀ s, p s = z → q s = z) : Derive gs q

theorem invariant {u v : Row} {rs : Rows} {p : Val} (dj : disjoint (u :: v :: rs))
    (inh : inhabitedRows (u :: v :: rs)) (a : Derive (u :: v :: rs) p) :
    good (u :: v :: rs) p := by
  induction a with
  | input c h =>
    rcases memBoth h with r|s
    · obtain ⟨_,hr,rfl⟩ := fromPos r
      exact goodPositive dj inh hr
    · obtain ⟨_,ht,rfl⟩ := fromNeg s
      exact goodNegative dj ht
  | zero _ h => exact goodZero (h _) (fun _ _ _ _ => h _)
  | add _ _ ia ib => exact goodAdd ia ib
  | lift _ l h ih =>
    obtain ⟨a,b⟩ := goodVanish ih l
    exact goodZero (h _ a) (fun _ hr _ hs => h _ (b _ hr _ hs))

theorem noOne {u v : Row} {rs : Rows} (dj : disjoint (u :: v :: rs))
    (inh : inhabitedRows (u :: v :: rs)) : ¬ Derive (u :: v :: rs) (fun _ => o) := by
  intro h
  have l : low (u :: v :: rs) (fun _ => o) :=
    fun _ hr => deltaConst (a := o) (fun _ _ => rfl) (inh _ hr)
  have e : o = z := (goodVanish (invariant dj inh h) l).1
  cases e

theorem nonemptyRows (d b g : Nat) : inhabitedRows (uniform (d+1) b g) := by
  induction g generalizing b with
  | zero => exact fun _ h => nomatch h
  | succ g ih =>
    intro r hr
    rcases mem_head_or_tail hr with e|h
    · subst r
      exact fun e => nomatch e
    · exact ih _ _ h

theorem noOneUniform (g d : Nat) :
    ¬ Derive (uniform (d+1) 0 (g+2)) (fun _ => o) := by
  have dj := uniformDisjoint (d+1) 0 (g+2)
  have inh := nonemptyRows d 0 (g+2)
  rw [uniform,uniform] at dj inh ⊢
  exact noOne dj inh

theorem fourByFourGap :
    (¬ Satisfiable (family 4 4 (fun _ => true))) ∧
    ¬ Derive (uniform 4 0 4) (fun _ => o) :=
  ⟨full 4 4,noOneUniform 2 3⟩

/-- A low-degree line is a sum of functions on fewer than d coordinates.
Each such function has a squarefree expansion of degree below d. -/
def depends (vs : Row) (p : Val) :=
  ∀ a b : Row, (∀ x ∈ vs, chosen a x = chosen b x) → p a = p b

inductive Below (d : Nat) : Val → Prop where
  | localTerm (p : Val) (vs : Row) (small : vs.length < d) (h : depends vs p) : Below d p
  | add {p q : Val} (a : Below d p) (b : Below d q) : Below d (fun s => plus (p s) (q s))

theorem dropCoord {v : Nat} {vs : Row} (h : v ∈ vs) :
    ∃ us : Row, vs.length = us.length + 1 ∧ ∀ x ∈ vs, x ≠ v → x ∈ us := by
  induction vs with
  | nil => cases h
  | cons y ys ih =>
    rcases mem_head_or_tail h with e|ht
    · subst v
      exact ⟨ys,rfl,fun x hx k => (mem_head_or_tail hx).resolve_left k⟩
    · obtain ⟨us,l,f⟩ := ih ht
      refine ⟨y :: us,congrArg Nat.succ l,?_⟩
      intro x hx k
      rcases mem_head_or_tail hx with e|u
      · subst x
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (f x u k)

theorem inOrOut (x : Nat) (vs : Row) : x ∈ vs ∨ x ∉ vs := by
  induction vs with
  | nil => exact .inr (fun e => nomatch e)
  | cons y ys ih =>
    by_cases e : x = y
    · subst x
      exact .inl List.mem_cons_self
    · exact ih.elim (fun h => .inl (List.mem_cons_of_mem _ h))
        (fun h => .inr (fun b => (mem_head_or_tail b).elim e h))

theorem uncovered {vs r : Row} (dj : distinct r) (l : vs.length < r.length) :
    ∃ x ∈ r, x ∉ vs := by
  induction r generalizing vs with
  | nil => exact (Nat.not_lt_zero _ l).elim
  | cons y ys ih =>
    rcases inOrOut y vs with h|h
    · obtain ⟨us,k,f⟩ := dropCoord h
      rw [k] at l
      obtain ⟨x,hx,b⟩ := ih (vs := us) dj.2 (Nat.lt_of_succ_lt_succ l)
      have ne : x ≠ y := by
        intro e
        subst x
        exact dj.1 hx
      exact ⟨x,List.mem_cons_of_mem _ hx,fun u => b (f x u ne)⟩
    · exact ⟨y,List.mem_cons_self,h⟩

theorem deltaEq {p q : Val} (e : ∀ s, p s = q s) (r : Row) : delta p r = delta q r := by
  induction r generalizing p q with
  | nil => exact e _
  | cons x xs ih =>
    rw [delta,delta,ih e,
      ih (p := fun s => p (x :: s)) (q := fun s => q (x :: s)) (fun s => e _)]

theorem deltaMissing {p : Val} {r vs : Row} {x : Nat} (h : depends vs p)
    (hx : x ∈ r) (ne : x ∉ vs) : delta p r = z := by
  induction r generalizing p with
  | nil => cases hx
  | cons y ys ih =>
    rw [delta]
    rcases mem_head_or_tail hx with e|u
    · subst y
      have eq : ∀ s, p s = p (x :: s) := by
        intro s
        apply h
        intro i hi
        have no : i ≠ x := by
          intro e
          subst i
          exact ne hi
        change chosen s i = (if i = x then true else chosen s i)
        rw [ite_eq_right no]
      rw [deltaEq (p := p) (q := fun s => p (x :: s)) eq,cancel]
    · have dep : depends vs (fun s => p (y :: s)) := by
        intro a b k
        apply h
        intro i hi
        change (if i = y then true else chosen a i) = (if i = y then true else chosen b i)
        rw [k _ hi]
      rw [ih h u,ih dep u,cancel]

theorem belowLow {d : Nat} {gs : Rows} {p : Val}
    (rows : ∀ r ∈ gs, distinct r ∧ d ≤ r.length) (h : Below d p) : low gs p := by
  induction h with
  | localTerm p vs small dep =>
    intro r hr
    obtain ⟨dj,le⟩ := rows r hr
    obtain ⟨_,hx,ne⟩ := uncovered dj (Nat.lt_of_lt_of_le small le)
    exact deltaMissing dep hx ne
  | add _ _ ih jh =>
    intro r hr
    rw [deltaAdd,ih _ hr,jh _ hr]
    rfl

theorem regularRows (d b g : Nat) :
    ∀ r ∈ uniform d b g, distinct r ∧ d ≤ r.length := by
  induction g generalizing b with
  | zero => exact fun _ h => nomatch h
  | succ g ih =>
    intro r hr
    rcases mem_head_or_tail hr with e|h
    · subst r
      exact ⟨intervalDistinct _ _,Nat.le_of_eq (intervalLength _ _).symm⟩
    · exact ih _ _ h

theorem boundedLift {p q : Val} {d b g : Nat} (a : Derive (uniform d b g) p)
    (l : Below d p) (h : ∀ s, p s = z → q s = z) : Derive (uniform d b g) q :=
  .lift a (belowLow (regularRows _ _ _) l) h

end Transversal
