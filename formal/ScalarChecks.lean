import Scalar

/-! Small interpreter diagnostics. These are finite examples, separate from
    the general kernel proofs in Scalar.lean. -/
namespace ScalarChecks
open Scalar

/-- A small program testing whether some byte is nonzero. Store then load
    exercises initialized working memory and the 0-based addressing rule. -/
def anySet : Program 5 13 where
  lengthReg := 0
  code i := match i.val with
  | 0 => .branch 0 true (.label 11)
  | 1 => .read 2 1
  | 2 => .store 1 2
  | 3 => .load 3 1
  | 4 => .branch 3 false (.label 9)
  | 5 => .alu 1 .add (.reg 1) (.imm 1)
  | 6 => .alu 4 .lt (.reg 1) (.reg 0)
  | 7 => .branch 4 false (.label 1)
  | 8 => .jump (.label 11)
  | 9 => .out (.imm 1)
  | 10 => .halt
  | 11 => .out (.imm 0)
  | _ => .halt

#guard decideBytes anySet [] 2 == none
#guard decideBytes anySet [] 3 == some false
#guard decideBytes anySet [0,0,9] 21 == some true
#guard decideBytes anySet [0,0,9] 20 == none
#guard decideBytes anySet [0,0,0] 25 == some false
#guard decideBytes anySet [0,0,0] 24 == none
#guard decideBytes anySet [255,0,0] 7 == some true
#guard decideBytes anySet [255,0,0] 6 == none

def first (op : Instr 2 3) : Program 2 3 where
  lengthReg := 0
  code i := match i.val with
  | 0 => op
  | 1 => .out (.reg 1)
  | _ => .halt

#guard width 0 == 9
#guard width 1 == 10
#guard width 2 == 10
#guard width 3 == 11
#guard decideBytes (first (.read 1 0)) [1] 3 == none
#guard decideBytes (first (.read 1 1)) [1] 3 == some true
#guard decideBytes (first (.load 1 1)) [1] 3 == none
#guard decideBytes (first (.out (.imm 0))) [1] 3 == none
#guard decideBytes (first .halt) [1] 3 == none
#guard decideBytes (first (.alu 1 .add (.imm 1023) (.imm 2))) [1] 3 == some true
#guard decideBytes (first (.alu 1 .sub (.imm 0) (.imm 1023))) [1] 3 == some true
#guard decideBytes (first (.alu 1 .shr (.imm 512) (.imm 9))) [1] 3 == some true
#guard decideBytes (first (.alu 1 .shl (.imm 0) (.imm 10))) [1] 3 == none
#guard decideBytes (first (.alu 1 (.bits xor) (.imm 7) (.imm 6))) [1] 3 == some true
#guard decideBytes (first (.jump (.indirect 0))) [1] 3 == some false
#guard decideBytes (first (.jump (.indirect 0))) [1,2,3] 3 == none
#guard decideBytes (first (.jump (.label 0))) [1] 50 == none

end ScalarChecks
