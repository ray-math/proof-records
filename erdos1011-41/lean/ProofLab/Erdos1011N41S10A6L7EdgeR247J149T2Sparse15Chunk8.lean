import ProofLab.Erdos1011PricingLPSparse

namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk8 : List Erdos1011Row :=
  [⟨[(29, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(249, (1 : Int)), (366, (1 : Int)), (377, (1 : Int)), (396, (1 : Int)), (428, (1 : Int)), (489, (1 : Int)), (493, (1 : Int)), (501, (1 : Int)), (504, (1 : Int)), (505, (3 : Int)), (622, (1 : Int)), (633, (1 : Int)), (652, (1 : Int)), (684, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (757, (1 : Int)), (760, (1 : Int)), (761, (3 : Int)), (870, (1 : Int)), (873, (1 : Int)), (877, (1 : Int)), (878, (3 : Int)), (885, (1 : Int)), (888, (1 : Int)), (889, (3 : Int)), (900, (1 : Int)), (908, (3 : Int)), (932, (1 : Int)), (940, (3 : Int)), (997, (1 : Int)), (1000, (1 : Int)), (1001, (3 : Int)), (1004, (1 : Int)), (1005, (3 : Int)), (1012, (1 : Int)), (1013, (3 : Int)), (1016, (3 : Int)), (1017, (5 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (19 : Int)⟩,
    ⟨[(366, (1 : Int)), (396, (1 : Int)), (428, (1 : Int)), (505, (2 : Int)), (622, (1 : Int)), (652, (1 : Int)), (684, (1 : Int)), (761, (2 : Int)), (870, (1 : Int)), (878, (3 : Int)), (889, (2 : Int)), (900, (1 : Int)), (908, (3 : Int)), (932, (1 : Int)), (940, (3 : Int)), (1001, (2 : Int)), (1005, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (1017, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-4 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk8_eq : erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk8 = erdos1011LPSelectRows (erdos1011LPRows 10 7 6 71 19 1 247 149 2) [1276, 1295, 1306, 1317, 1333, 1344, 1360, 1376, 1593, 1594, 1713, 1714] := by
  decide +kernel

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk8_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk8) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
