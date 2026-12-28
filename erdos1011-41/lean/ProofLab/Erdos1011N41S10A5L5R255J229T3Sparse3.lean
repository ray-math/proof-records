import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (16 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part0_eq : erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 3) [0, 36, 64, 85, 86, 87, 150, 185, 186, 191, 192, 216, 217, 222, 223, 262, 263, 273, 274, 304, 310, 350, 351, 361] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part1 : List Erdos1011Row := [⟨[(17, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (364, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (372, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part1_eq : erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 3) [362, 408, 419, 462, 463, 486, 487, 504, 505, 528, 536, 539, 546, 553, 579, 583, 589, 593, 597, 600, 604, 608, 636, 640] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part2 : List Erdos1011Row := [⟨[(68, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part2_eq : erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 3) [650, 654, 661, 665, 698, 710, 711, 716, 725, 726, 732, 739, 740, 743, 751, 756, 761, 787, 791, 801, 805, 808, 812, 816] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part3 : List Erdos1011Row := [⟨[(8, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part3_eq : erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 3) [849, 861, 867, 876, 884, 891, 894, 895, 901, 902, 907, 913, 1074, 1075, 1082, 1084, 1092, 1099, 1101, 1125, 1127, 1132, 1135, 1139] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part4 : List Erdos1011Row := [⟨[(59, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part4_eq : erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 3) [1143, 1146, 1150, 1154, 1158, 1182, 1184, 1196, 1200, 1207, 1211, 1214, 1244, 1247, 1249, 1256, 1257, 1259, 1271, 1279, 1285, 1286, 1289, 1297] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part5 : List Erdos1011Row := [⟨[(29, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(740, (1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part5_eq : erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 3) [1302, 1309, 1333, 1335, 1337, 1340, 1347, 1351, 1358, 1362, 1365, 1398, 1401, 1407, 1408, 1410, 1422, 1430, 1436, 1437, 1440, 1448, 1453, 1459] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part6 : List Erdos1011Row := [⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part6_eq : erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 3) [1492, 1501, 1502, 1504, 1507, 1523, 1524, 1531, 1541, 1542, 1547, 1552, 1565, 1568, 1571, 1590, 1593, 1604, 1612, 1615, 1623, 1624, 1625, 1638] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part7 : List Erdos1011Row := [⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(886, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part7_eq : erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 3) [1639, 1640, 1643, 1649, 1652, 1656, 1657, 1658, 1659, 1660, 1668, 1669, 1701, 1714, 1719, 1729, 1736, 1743, 1747, 1754, 1765, 1795, 1808, 1813] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part8 : List Erdos1011Row := [⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part8_eq : erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part8 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 3) [1830, 1837, 1848, 1854, 1859, 1871, 1894, 1899, 1908, 1910, 1919, 1921, 1951, 1969, 1986, 1993, 2004, 2010, 2015, 2027, 2050, 2053, 2064, 2066] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part8, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part9 : List Erdos1011Row := [⟨[(59, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(329, (2 : Int)), (358, (1 : Int)), (364, (1 : Int)), (372, (1 : Int)), (457, (2 : Int)), (521, (2 : Int)), (553, (2 : Int)), (581, (2 : Int)), (584, (2 : Int)), (614, (1 : Int)), (620, (1 : Int)), (628, (1 : Int)), (713, (2 : Int)), (777, (2 : Int)), (809, (2 : Int)), (837, (2 : Int)), (840, (2 : Int)), (870, (3 : Int)), (876, (3 : Int)), (878, (2 : Int)), (884, (3 : Int)), (886, (2 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (968, (2 : Int)), (1001, (2 : Int)), (1029, (2 : Int)), (1032, (2 : Int)), (1061, (2 : Int)), (1064, (2 : Int)), (1092, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (8 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part9_eq : erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part9 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 3) [2075, 2077, 2089, 2112, 2117, 2128, 2137, 2145, 2150, 2223, 2384, 2385, 2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part9, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part10 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int)), (376, (1 : Int)), (404, (1 : Int)), (406, (1 : Int)), (408, (1 : Int)), (436, (1 : Int)), (438, (1 : Int)), (440, (1 : Int)), (468, (1 : Int)), (470, (1 : Int)), (472, (1 : Int)), (500, (1 : Int)), (502, (1 : Int)), (504, (1 : Int)), (532, (1 : Int)), (534, (1 : Int)), (536, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (596, (1 : Int)), (632, (1 : Int)), (660, (1 : Int)), (662, (1 : Int)), (664, (1 : Int)), (692, (1 : Int)), (694, (1 : Int)), (696, (1 : Int)), (724, (1 : Int)), (726, (1 : Int)), (728, (1 : Int)), (756, (1 : Int)), (758, (1 : Int)), (760, (1 : Int)), (788, (1 : Int)), (790, (1 : Int)), (792, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (852, (1 : Int)), (888, (1 : Int)), (916, (1 : Int)), (918, (1 : Int)), (920, (1 : Int)), (948, (1 : Int)), (950, (1 : Int)), (952, (1 : Int)), (980, (1 : Int)), (1012, (1 : Int)), (1014, (1 : Int)), (1016, (1 : Int)), (1044, (1 : Int)), (1076, (1 : Int))], none, some (59 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part10, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part10,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part11 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int)), (238, (1 : Int)), (270, (1 : Int)), (302, (1 : Int)), (334, (1 : Int)), (365, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (428, (1 : Int)), (429, (1 : Int)), (430, (1 : Int)), (460, (1 : Int)), (461, (1 : Int)), (462, (1 : Int)), (492, (1 : Int)), (493, (1 : Int)), (494, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (556, (1 : Int)), (557, (1 : Int)), (558, (1 : Int)), (588, (1 : Int)), (621, (1 : Int)), (652, (1 : Int)), (653, (1 : Int)), (654, (1 : Int)), (684, (1 : Int)), (685, (1 : Int)), (686, (1 : Int)), (716, (1 : Int)), (717, (1 : Int)), (718, (1 : Int)), (748, (1 : Int)), (749, (1 : Int)), (750, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (812, (1 : Int)), (813, (1 : Int)), (814, (1 : Int)), (844, (1 : Int)), (877, (1 : Int)), (908, (1 : Int)), (909, (1 : Int)), (910, (1 : Int)), (940, (1 : Int)), (941, (1 : Int)), (942, (1 : Int)), (972, (1 : Int)), (1004, (1 : Int)), (1005, (1 : Int)), (1006, (1 : Int)), (1036, (1 : Int)), (1068, (1 : Int))], none, some (59 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part11, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part11,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse3 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part0 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part1 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part2 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part3 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part4 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part5 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part6 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part7 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part8 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part9 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part10 ++ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part11)))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part0 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part1 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part2 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part3 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part4 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part5 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part6 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part7 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part8 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part9 ++ (erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part10 ++ erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part11))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part10_sub r h
  exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_part11_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R255J229t3_sparse3_subset
end ProofLab.Erdos1011N41
