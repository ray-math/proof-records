import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse12_chunk8 : List Erdos1011Row :=
  [⟨[(8, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse12_chunk8_eq : erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse12_chunk8 = erdos1011LPSelectRows (erdos1011LPRows 10 7 6 71 19 1 247 149 2) [1271, 1275, 1276, 1278, 1286, 1297, 1308, 1319, 1335, 1346, 1362, 1378] := by
  decide +kernel

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse12_chunk8_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse12_chunk8) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse12_chunk8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
