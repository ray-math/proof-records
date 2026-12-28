import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse1_chunk7 : List Erdos1011Row :=
  [⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse1_chunk7_eq : erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse1_chunk7 = erdos1011LPSelectRows (erdos1011LPRows 10 7 6 71 19 1 247 149 2) [1209, 1210, 1229, 1238, 1260, 1262, 1263, 1272, 1341, 1355, 1369, 1373] := by
  decide +kernel

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse1_chunk7_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse1_chunk7) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse1_chunk7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
