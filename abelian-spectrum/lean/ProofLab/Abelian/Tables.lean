import ProofLab.Abelian.RoundData
import ProofLab.Abelian.Transfer

/-! Scaled inverses for the two substitution lengths and the three cut tables. -/
namespace ProofLab.Abelian

open RoundCheck

/-- The first row and its three cyclic right shifts. -/
def circulant (a b c d : ℤ) : Vec →+ Vec where
  toFun v i := match i.val with
    | 0 => a * v 0 + b * v 1 + c * v 2 + d * v 3
    | 1 => d * v 0 + a * v 1 + b * v 2 + c * v 3
    | 2 => c * v 0 + d * v 1 + a * v 2 + b * v 3
    | _ => b * v 0 + c * v 1 + d * v 2 + a * v 3
  map_zero' := by funext i; fin_cases i <;> simp
  map_add' v w := by funext i; fin_cases i <;> simp [mul_add] <;> abel

def scale85 : Scale := ⟨circulant (-701) (-531) 4059 (-2316), 43435, by decide⟩

def scale109 : Scale := ⟨circulant (-5749) 3625 2099 682, 71613, by decide⟩

structure CutTable where
  s : Scale
  width : ℕ
  split : ℕ
  margin : ℕ
  bound : ℕ
  first : Index
  middle : Index
  last : Index

def CutTable.table (C : CutTable) : Table where
  s := C.s
  width := C.width
  split := C.split
  margin := C.margin
  bound := C.bound
  first x := C.first.contains (key C.s.m.toNat) x = true
  middle x := C.middle.contains (twice C.s.m.toNat) x = true
  last x := C.last.contains (key C.s.m.toNat) x = true

def uniformCuts : CutTable :=
  ⟨scale85, 85, 42, 0, 14, firstUniformCuts, middleUniformCuts, lastUniformCuts⟩

def cuts85 : CutTable :=
  ⟨scale85, 85, 42, 10, 30, first85Cuts, middle85Cuts, last85Cuts⟩

def cuts109 : CutTable :=
  ⟨scale109, 109, 54, 12, 40, first109Cuts, middle109Cuts, last109Cuts⟩

def uniformTable : Table := uniformCuts.table

def table85 : Table := cuts85.table

def table109 : Table := cuts109.table

end ProofLab.Abelian
