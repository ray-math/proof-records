import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part8 : List Erdos1011Row := [⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part8_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part8 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [1051, 1066, 1075, 1077, 1080, 1102, 1103, 1106, 1124, 1128, 1146, 1194] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part8, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part9 : List Erdos1011Row := [⟨[(78, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part9_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part9 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [1199, 1210, 1225, 1228, 1241, 1244, 1250, 1263, 1266, 1301, 1313, 1319] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part9, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part10 : List Erdos1011Row := [⟨[(67, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(366, (1 : Int)), (396, (1 : Int)), (428, (1 : Int)), (505, (2 : Int)), (622, (1 : Int)), (652, (1 : Int)), (684, (1 : Int)), (761, (2 : Int)), (870, (1 : Int)), (878, (3 : Int)), (889, (2 : Int)), (900, (1 : Int)), (908, (3 : Int)), (932, (1 : Int)), (940, (3 : Int)), (1001, (2 : Int)), (1005, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(366, (1 : Int)), (396, (1 : Int)), (428, (1 : Int)), (622, (1 : Int)), (652, (1 : Int)), (684, (1 : Int)), (870, (1 : Int)), (878, (3 : Int)), (900, (1 : Int)), (908, (3 : Int)), (932, (1 : Int)), (940, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-16 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part10_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part10 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [1323, 1330, 1343, 1345, 1353, 1359, 1365, 1367, 1486, 1488, 1605, 1606] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part10, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part11 : List Erdos1011Row := [⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part11_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part11 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [1608, 1609, 1610] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part11, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part8_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part9_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part10_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse55_part11_sub
end ProofLab.Erdos1011N41
