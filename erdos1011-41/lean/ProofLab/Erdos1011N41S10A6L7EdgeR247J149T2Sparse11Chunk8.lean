import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse11_chunk8 : List Erdos1011Row :=
  [⟨[(29, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(366, (2 : Int)), (396, (2 : Int)), (428, (2 : Int)), (505, (2 : Int)), (622, (2 : Int)), (652, (2 : Int)), (684, (2 : Int)), (761, (2 : Int)), (870, (2 : Int)), (878, (4 : Int)), (889, (2 : Int)), (900, (2 : Int)), (908, (4 : Int)), (910, (2 : Int)), (932, (2 : Int)), (940, (4 : Int)), (942, (2 : Int)), (1001, (2 : Int)), (1005, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (1017, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse11_chunk8_eq : erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse11_chunk8 = erdos1011LPSelectRows (erdos1011LPRows 10 7 6 71 19 1 247 149 2) [1276, 1279, 1373, 1384, 1395, 1406, 1417, 1433, 1444, 1460, 1476, 1573] := by
  decide +kernel

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse11_chunk8_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse11_chunk8) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse11_chunk8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
