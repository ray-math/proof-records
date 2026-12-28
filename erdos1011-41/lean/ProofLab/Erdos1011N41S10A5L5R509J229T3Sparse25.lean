import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (8, (1 : Int)), (28, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (16 : Int)⟩,
    ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (118, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part0_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [0, 13, 15, 64, 85, 86, 87, 150, 160, 163, 185, 191, 216, 222, 262, 263, 273, 274, 304, 310, 350, 361, 407, 408] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part1 : List Erdos1011Row := [⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part1_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [418, 419, 456, 461, 486, 488, 504, 505, 528, 539, 553, 579, 581, 583, 589, 593, 597, 600, 604, 608, 636, 640, 646, 650] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part2 : List Erdos1011Row := [⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part2_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [654, 657, 661, 665, 710, 711, 716, 725, 732, 739, 750, 751, 756, 787, 789, 791, 801, 805, 808, 816, 861, 862, 867, 876] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part3 : List Erdos1011Row := [⟨[(17, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part3_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [877, 883, 890, 891, 895, 902, 907, 955, 961, 970, 971, 984, 989, 996, 1001, 1055, 1057, 1058, 1066, 1068, 1071, 1075, 1082, 1084] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part4 : List Erdos1011Row := [⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part4_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1088, 1089, 1090, 1092, 1094, 1095, 1096, 1099, 1101, 1102, 1123, 1125, 1127, 1135, 1139, 1141, 1143, 1146, 1150, 1154, 1159, 1180, 1182, 1184] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part5 : List Erdos1011Row := [⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part5_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1192, 1196, 1198, 1200, 1203, 1207, 1211, 1244, 1247, 1256, 1257, 1259, 1262, 1278, 1279, 1285, 1286, 1289, 1296, 1302, 1333, 1335, 1343, 1347] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part6 : List Erdos1011Row := [⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part6_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1351, 1354, 1358, 1362, 1398, 1407, 1408, 1410, 1429, 1430, 1436, 1437, 1441, 1447, 1453, 1492, 1501, 1502, 1504, 1517, 1524, 1530, 1531, 1541] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part7 : List Erdos1011Row := [⟨[(79, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(886, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part7_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1542, 1547, 1565, 1574, 1575, 1579, 1582, 1587, 1601, 1603, 1612, 1614, 1615, 1617, 1623, 1624, 1625, 1643, 1652, 1659, 1663, 1668, 1713, 1714] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part8 : List Erdos1011Row := [⟨[(8, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part8_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part8 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1719, 1735, 1736, 1742, 1743, 1747, 1754, 1759, 1760, 1807, 1811, 1813, 1823, 1829, 1836, 1841, 1847, 1853, 1854, 1907, 1908, 1919, 1920, 1964] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part8, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part9 : List Erdos1011Row := [⟨[(8, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(110, (1 : Int)), (118, (1 : Int)), (329, (2 : Int)), (358, (1 : Int)), (620, (1 : Int)), (622, (3 : Int)), (628, (1 : Int)), (630, (3 : Int)), (713, (2 : Int)), (777, (2 : Int)), (809, (2 : Int)), (837, (2 : Int)), (838, (2 : Int)), (840, (2 : Int)), (868, (1 : Int)), (870, (3 : Int)), (878, (2 : Int)), (886, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-20 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part9_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part9 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1969, 1985, 1992, 1997, 2003, 2009, 2010, 2063, 2064, 2075, 2076, 2127, 2128, 2136, 2138, 2223, 2384, 2385, 2386, 2387, 2388, 2389, 2390, 2391] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part9, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part10 : List Erdos1011Row := [⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part10_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part10 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [2392, 2393] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part10, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part11 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int)), (376, (1 : Int)), (404, (1 : Int)), (406, (1 : Int)), (408, (1 : Int)), (436, (1 : Int)), (438, (1 : Int)), (440, (1 : Int)), (468, (1 : Int)), (470, (1 : Int)), (472, (1 : Int)), (500, (1 : Int)), (502, (1 : Int)), (504, (1 : Int)), (532, (1 : Int)), (534, (1 : Int)), (536, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (596, (1 : Int)), (632, (1 : Int)), (660, (1 : Int)), (662, (1 : Int)), (664, (1 : Int)), (692, (1 : Int)), (694, (1 : Int)), (696, (1 : Int)), (724, (1 : Int)), (726, (1 : Int)), (728, (1 : Int)), (756, (1 : Int)), (758, (1 : Int)), (760, (1 : Int)), (788, (1 : Int)), (790, (1 : Int)), (792, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (852, (1 : Int)), (888, (1 : Int)), (916, (1 : Int)), (918, (1 : Int)), (920, (1 : Int)), (948, (1 : Int)), (950, (1 : Int)), (952, (1 : Int)), (980, (1 : Int)), (1012, (1 : Int)), (1014, (1 : Int)), (1016, (1 : Int)), (1044, (1 : Int)), (1076, (1 : Int))], none, some (59 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part11, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part11,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part12 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int)), (238, (1 : Int)), (270, (1 : Int)), (302, (1 : Int)), (334, (1 : Int)), (365, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (428, (1 : Int)), (429, (1 : Int)), (430, (1 : Int)), (460, (1 : Int)), (461, (1 : Int)), (462, (1 : Int)), (492, (1 : Int)), (493, (1 : Int)), (494, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (556, (1 : Int)), (557, (1 : Int)), (558, (1 : Int)), (588, (1 : Int)), (621, (1 : Int)), (652, (1 : Int)), (653, (1 : Int)), (654, (1 : Int)), (684, (1 : Int)), (685, (1 : Int)), (686, (1 : Int)), (716, (1 : Int)), (717, (1 : Int)), (718, (1 : Int)), (748, (1 : Int)), (749, (1 : Int)), (750, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (812, (1 : Int)), (813, (1 : Int)), (814, (1 : Int)), (844, (1 : Int)), (877, (1 : Int)), (908, (1 : Int)), (909, (1 : Int)), (910, (1 : Int)), (940, (1 : Int)), (941, (1 : Int)), (942, (1 : Int)), (972, (1 : Int)), (1004, (1 : Int)), (1005, (1 : Int)), (1006, (1 : Int)), (1036, (1 : Int)), (1068, (1 : Int))], none, some (59 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part12, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part12,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse25 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part0 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part1 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part2 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part3 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part4 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part5 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part6 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part7 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part8 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part9 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part10 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part11 ++ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part12))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part0 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part1 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part2 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part3 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part4 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part5 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part6 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part7 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part8 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part9 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part10 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part11 ++ erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part12)))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part11_sub r h
  exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_part12_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R509J229t3_sparse25_subset
end ProofLab.Erdos1011N41
