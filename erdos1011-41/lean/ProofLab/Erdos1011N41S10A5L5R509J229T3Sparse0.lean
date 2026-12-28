import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (8, (1 : Int)), (38, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (118, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part0_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [0, 6, 15, 19, 36, 64, 85, 86, 87, 160, 163, 185, 186, 191, 192, 216, 217, 222, 223, 274, 276, 310, 361, 362] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part1 : List Erdos1011Row := [⟨[(45, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part1_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [363, 418, 419, 420, 459, 460, 504, 507, 528, 553, 597, 604, 608, 611, 654, 659, 661, 665, 668, 739, 740, 743, 750, 751] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part2 : List Erdos1011Row := [⟨[(58, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part2_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [761, 805, 808, 812, 816, 890, 891, 895, 901, 912, 913, 980, 989, 996, 1001, 1002, 1007, 1066, 1069, 1075, 1082, 1088, 1089, 1090] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part3 : List Erdos1011Row := [⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(740, (1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part3_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1092, 1094, 1095, 1096, 1099, 1101, 1143, 1150, 1154, 1157, 1158, 1200, 1207, 1211, 1214, 1247, 1286, 1297, 1302, 1308, 1309, 1351, 1358, 1362] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part4 : List Erdos1011Row := [⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part4_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1398, 1401, 1436, 1437, 1447, 1448, 1453, 1489, 1492, 1530, 1541, 1542, 1547, 1565, 1571, 1579, 1581, 1587, 1593, 1614, 1615, 1617, 1623, 1624] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part5 : List Erdos1011Row := [⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(110, (1 : Int)), (118, (1 : Int)), (329, (2 : Int)), (358, (1 : Int)), (620, (1 : Int)), (622, (3 : Int)), (628, (1 : Int)), (630, (3 : Int)), (713, (2 : Int)), (777, (2 : Int)), (809, (2 : Int)), (837, (2 : Int)), (838, (2 : Int)), (840, (2 : Int)), (868, (1 : Int)), (870, (3 : Int)), (878, (2 : Int)), (886, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-20 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part5_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1625, 1652, 1663, 1669, 1742, 1743, 1753, 1754, 1760, 1764, 1837, 1848, 1854, 1918, 1919, 1993, 2004, 2010, 2074, 2077, 2139, 2223, 2384, 2385] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part6 : List Erdos1011Row := [⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part6_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part7 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int)), (376, (1 : Int)), (404, (1 : Int)), (406, (1 : Int)), (408, (1 : Int)), (436, (1 : Int)), (438, (1 : Int)), (440, (1 : Int)), (468, (1 : Int)), (470, (1 : Int)), (472, (1 : Int)), (500, (1 : Int)), (502, (1 : Int)), (504, (1 : Int)), (532, (1 : Int)), (534, (1 : Int)), (536, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (596, (1 : Int)), (632, (1 : Int)), (660, (1 : Int)), (662, (1 : Int)), (664, (1 : Int)), (692, (1 : Int)), (694, (1 : Int)), (696, (1 : Int)), (724, (1 : Int)), (726, (1 : Int)), (728, (1 : Int)), (756, (1 : Int)), (758, (1 : Int)), (760, (1 : Int)), (788, (1 : Int)), (790, (1 : Int)), (792, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (852, (1 : Int)), (888, (1 : Int)), (916, (1 : Int)), (918, (1 : Int)), (920, (1 : Int)), (948, (1 : Int)), (950, (1 : Int)), (952, (1 : Int)), (980, (1 : Int)), (1012, (1 : Int)), (1014, (1 : Int)), (1016, (1 : Int)), (1044, (1 : Int)), (1076, (1 : Int))], none, some (59 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part7,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part8 : List Erdos1011Row := [⟨[(1166, (1 : Int)), (142, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1198, (1 : Int)), (174, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part8_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part8 = erdos1011LPSelectRows (coverPreRows 10 5 509 3 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 509)) [5, 8] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part8, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part8_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse0 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part0 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part1 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part2 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part3 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part4 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part5 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part6 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part7 ++ erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part8))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse0, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part0 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part1 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part2 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part3 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part4 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part5 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part6 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part7 ++ erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part8)))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part7_sub r h
  exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_part8_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R509J229t3_sparse0_subset
end ProofLab.Erdos1011N41
