import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse6_chunk1 : List Erdos1011Row :=
  [⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse6_chunk1_eq : erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse6_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 7 6 71 19 1 247 149 2) [100, 110, 121, 122, 123, 206, 237, 264, 266, 280, 285, 326] := by
  decide +kernel

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse6_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse6_chunk1) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse6_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
