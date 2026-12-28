import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse14_chunk4 : List Erdos1011Row :=
  [⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse14_chunk4_eq : erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse14_chunk4 = erdos1011LPSelectRows (erdos1011LPRows 10 7 6 71 19 1 247 149 2) [1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1193, 1206, 1218, 1240] := by
  decide +kernel

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse14_chunk4_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse14_chunk4) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse14_chunk4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
