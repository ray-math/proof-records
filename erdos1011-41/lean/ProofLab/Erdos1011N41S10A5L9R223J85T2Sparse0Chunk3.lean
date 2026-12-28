import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk3 : List Erdos1011Row :=
  [⟨[(29, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk3_eq : erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk3 = erdos1011LPSelectRows (erdos1011LPRows 10 9 5 71 21 0 223 85 2) [519, 522, 600, 601, 603, 617, 625, 643, 667, 675, 676, 689] := by
  decide +kernel

theorem erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk3) :
    r ∈ erdos1011LPRows 10 9 5 71 21 0 223 85 2 := by
  rw [erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
