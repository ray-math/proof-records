import ProofLab.Erdos1011N41DirectSubsetHelper
import ProofLab.Erdos1011PricingLPSparse
namespace ProofLab.Erdos1011N41
def coverPreRows (s ell R t : Nat)
    (U : List Nat) (cand : List (Nat × Nat))
    (Fs : List Nat) : List Erdos1011Row :=
  match t with
  | 0 => []
  | 1 => []
  | _ + 2 =>
    ⟨Fs.map (fun I => (1124 + I, (1 : Int))), none,
        some ((t : Int) - 1)⟩ ::
      (Fs.map fun I =>
        ⟨[(1124 + I, (1 : Int)), (100 + I, (1 : Int))],
          none, some 1⟩) ++
      ((List.range s).filterMap fun v =>
        if R.testBit v then none
        else some ⟨(Fs.filter (fun I => I.testBit v)).map
          (fun I => (1124 + I, (-1 : Int))), none, some (-1)⟩)
theorem cover_pre_into_rows (s ell R k : Nat) (U : List Nat) (cand : List (Nat × Nat))
    (Fs : List Nat) (row : Erdos1011Row)
    (h : row ∈ coverPreRows s ell R (k+2) U cand Fs) :
    row ∈ erdos1011LPCoverRows s ell R (k+2) U cand Fs := by
  unfold coverPreRows at h
  unfold erdos1011LPCoverRows
  simp only [List.mem_cons,List.mem_append] at h ⊢
  tauto
#print axioms cover_pre_into_rows
end ProofLab.Erdos1011N41
