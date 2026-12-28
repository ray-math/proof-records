import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part12 : List Erdos1011Row := [⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part12_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part12 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [1077, 1078, 1081, 1083, 1102, 1115, 1120, 1123, 1125, 1159, 1173, 1182] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part12, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part12_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part13 : List Erdos1011Row := [⟨[(29, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part13_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part13 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [1187, 1189, 1195, 1198, 1203, 1207, 1213, 1222, 1229, 1234, 1236, 1242] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part13, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part13_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part14 : List Erdos1011Row := [⟨[(79, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part14_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part14 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [1258, 1264, 1272, 1276, 1282, 1291, 1298, 1304, 1316, 1320, 1327, 1338] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part14_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part14, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part14_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part15 : List Erdos1011Row := [⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(249, (2 : Int)), (366, (1 : Int)), (377, (2 : Int)), (396, (1 : Int)), (428, (1 : Int)), (489, (2 : Int)), (493, (2 : Int)), (501, (2 : Int)), (504, (2 : Int)), (505, (4 : Int)), (622, (1 : Int)), (633, (2 : Int)), (652, (1 : Int)), (684, (1 : Int)), (745, (2 : Int)), (749, (2 : Int)), (757, (2 : Int)), (760, (2 : Int)), (761, (4 : Int)), (870, (1 : Int)), (873, (2 : Int)), (877, (2 : Int)), (878, (3 : Int)), (885, (2 : Int)), (888, (2 : Int)), (889, (4 : Int)), (900, (1 : Int)), (908, (3 : Int)), (932, (1 : Int)), (940, (3 : Int)), (997, (2 : Int)), (1000, (2 : Int)), (1001, (4 : Int)), (1004, (2 : Int)), (1005, (4 : Int)), (1012, (2 : Int)), (1013, (4 : Int)), (1016, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (34 : Int)⟩,
    ⟨[(249, (1 : Int)), (366, (1 : Int)), (377, (1 : Int)), (396, (1 : Int)), (428, (1 : Int)), (489, (1 : Int)), (493, (1 : Int)), (501, (1 : Int)), (504, (1 : Int)), (505, (3 : Int)), (622, (1 : Int)), (633, (1 : Int)), (652, (1 : Int)), (684, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (757, (1 : Int)), (760, (1 : Int)), (761, (3 : Int)), (870, (1 : Int)), (873, (1 : Int)), (877, (1 : Int)), (878, (3 : Int)), (885, (1 : Int)), (888, (1 : Int)), (889, (3 : Int)), (900, (1 : Int)), (908, (3 : Int)), (932, (1 : Int)), (940, (3 : Int)), (997, (1 : Int)), (1000, (1 : Int)), (1001, (3 : Int)), (1004, (1 : Int)), (1005, (3 : Int)), (1012, (1 : Int)), (1013, (3 : Int)), (1016, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (12 : Int)⟩,
    ⟨[(366, (1 : Int)), (396, (1 : Int)), (428, (1 : Int)), (505, (2 : Int)), (622, (1 : Int)), (652, (1 : Int)), (684, (1 : Int)), (761, (2 : Int)), (870, (1 : Int)), (878, (3 : Int)), (889, (2 : Int)), (900, (1 : Int)), (908, (3 : Int)), (932, (1 : Int)), (940, (3 : Int)), (1001, (2 : Int)), (1005, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part15_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part15 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [1344, 1349, 1353, 1360, 1371, 1484, 1485, 1486, 1605, 1606, 1608, 1609] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part15_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part15, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part15_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part12_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part13_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part14_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse87_part15_sub
end ProofLab.Erdos1011N41
