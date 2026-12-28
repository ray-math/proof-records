import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk1 : List Erdos1011Row :=
  [⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (377, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk1_eq : erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 7 6 71 19 1 247 149 2) [123, 223, 234, 238, 242, 249, 253, 260, 267, 327, 348, 373] := by
  decide +kernel

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk1) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
