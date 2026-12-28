import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part8 : List Erdos1011Row := [⟨[(28, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part8_eq : erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part8 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 2) [1056, 1063, 1092, 1093, 1094, 1096, 1097, 1098, 1100, 1103, 1117, 1124] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part8, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part9 : List Erdos1011Row := [⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part9_eq : erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part9 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 2) [1135, 1142, 1153, 1164, 1172, 1178, 1194, 1199, 1203, 1210, 1222, 1241] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part9, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part10 : List Erdos1011Row := [⟨[(48, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part10_eq : erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part10 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 2) [1244, 1247, 1251, 1263, 1266, 1268, 1272, 1279, 1291, 1305, 1313, 1325] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part10, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part11 : List Erdos1011Row := [⟨[(69, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(505, (2 : Int)), (761, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (889, (2 : Int)), (900, (2 : Int)), (932, (2 : Int)), (1001, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-16 : Int)⟩,
    ⟨[(505, (1 : Int)), (761, (1 : Int)), (870, (2 : Int)), (876, (2 : Int)), (889, (1 : Int)), (900, (2 : Int)), (932, (2 : Int)), (1001, (1 : Int)), (1013, (1 : Int)), (1016, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-18 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part11_eq : erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part11 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 2) [1336, 1347, 1358, 1369, 1465, 1466, 1605, 1606, 1608, 1609, 1610] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part11, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part8_sub
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part9_sub
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part10_sub
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse23_part11_sub
end ProofLab.Erdos1011N41
