import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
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
    ⟨[(17, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part0_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [0, 13, 15, 64, 85, 86, 87, 150, 160, 163, 185, 191, 216, 222, 262, 263, 273, 304, 310, 350, 361, 407, 418, 419] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part1 : List Erdos1011Row := [⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part1_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [459, 461, 486, 487, 504, 528, 534, 539, 553, 567, 574, 579, 583, 589, 593, 597, 600, 608, 624, 631, 636, 640, 646, 650] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part2 : List Erdos1011Row := [⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (488, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part2_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [654, 661, 665, 690, 701, 710, 711, 713, 716, 725, 732, 739, 750, 751, 756, 775, 782, 787, 791, 801, 805, 808, 812, 816] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part3 : List Erdos1011Row := [⟨[(28, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part3_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [841, 852, 861, 862, 867, 877, 884, 890, 901, 902, 907, 935, 946, 955, 956, 958, 961, 977, 984, 985, 995, 996, 1001, 1041] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part4 : List Erdos1011Row := [⟨[(58, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part4_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1055, 1058, 1068, 1071, 1072, 1075, 1076, 1079, 1082, 1084, 1088, 1089, 1090, 1092, 1094, 1095, 1096, 1099, 1114, 1118, 1125, 1127, 1135, 1139] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part5 : List Erdos1011Row := [⟨[(59, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part5_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1143, 1146, 1154, 1157, 1171, 1175, 1182, 1184, 1192, 1200, 1203, 1211, 1214, 1238, 1244, 1247, 1256, 1257, 1259, 1272, 1278, 1285, 1289, 1290] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part6 : List Erdos1011Row := [⟨[(29, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part6_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1302, 1307, 1322, 1326, 1333, 1335, 1337, 1343, 1347, 1351, 1354, 1362, 1365, 1389, 1395, 1398, 1407, 1410, 1422, 1430, 1436, 1441, 1447, 1453] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part7 : List Erdos1011Row := [⟨[(59, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part7_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1458, 1483, 1489, 1492, 1502, 1504, 1507, 1517, 1524, 1530, 1531, 1534, 1547, 1553, 1565, 1568, 1570, 1573, 1574, 1575, 1579, 1582, 1587, 1592] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part8 : List Erdos1011Row := [⟨[(79, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(878, (1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(886, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part8_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part8 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1593, 1601, 1612, 1615, 1617, 1623, 1624, 1625, 1634, 1643, 1648, 1652, 1653, 1659, 1663, 1668, 1693, 1704, 1713, 1719, 1735, 1742, 1743, 1747] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part8, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part9 : List Erdos1011Row := [⟨[(58, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part9_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part9 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1753, 1759, 1787, 1798, 1807, 1808, 1811, 1813, 1829, 1836, 1841, 1847, 1853, 1893, 1907, 1909, 1918, 1920, 1943, 1954, 1963, 1964, 1969, 1985] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part9, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part10 : List Erdos1011Row := [⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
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
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part10_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part10 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1992, 2003, 2009, 2049, 2063, 2065, 2074, 2076, 2111, 2125, 2127, 2136, 2138, 2223, 2384, 2385, 2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part10, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part11 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int)), (376, (1 : Int)), (404, (1 : Int)), (406, (1 : Int)), (408, (1 : Int)), (436, (1 : Int)), (438, (1 : Int)), (440, (1 : Int)), (468, (1 : Int)), (470, (1 : Int)), (472, (1 : Int)), (500, (1 : Int)), (502, (1 : Int)), (504, (1 : Int)), (532, (1 : Int)), (534, (1 : Int)), (536, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (596, (1 : Int)), (632, (1 : Int)), (660, (1 : Int)), (662, (1 : Int)), (664, (1 : Int)), (692, (1 : Int)), (694, (1 : Int)), (696, (1 : Int)), (724, (1 : Int)), (726, (1 : Int)), (728, (1 : Int)), (756, (1 : Int)), (758, (1 : Int)), (760, (1 : Int)), (788, (1 : Int)), (790, (1 : Int)), (792, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (852, (1 : Int)), (888, (1 : Int)), (916, (1 : Int)), (918, (1 : Int)), (920, (1 : Int)), (948, (1 : Int)), (950, (1 : Int)), (952, (1 : Int)), (980, (1 : Int)), (1012, (1 : Int)), (1014, (1 : Int)), (1016, (1 : Int)), (1044, (1 : Int)), (1076, (1 : Int))], none, some (59 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part11, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part11,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part12 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int)), (238, (1 : Int)), (270, (1 : Int)), (302, (1 : Int)), (334, (1 : Int)), (365, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (428, (1 : Int)), (429, (1 : Int)), (430, (1 : Int)), (460, (1 : Int)), (461, (1 : Int)), (462, (1 : Int)), (492, (1 : Int)), (493, (1 : Int)), (494, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (556, (1 : Int)), (557, (1 : Int)), (558, (1 : Int)), (588, (1 : Int)), (621, (1 : Int)), (652, (1 : Int)), (653, (1 : Int)), (654, (1 : Int)), (684, (1 : Int)), (685, (1 : Int)), (686, (1 : Int)), (716, (1 : Int)), (717, (1 : Int)), (718, (1 : Int)), (748, (1 : Int)), (749, (1 : Int)), (750, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (812, (1 : Int)), (813, (1 : Int)), (814, (1 : Int)), (844, (1 : Int)), (877, (1 : Int)), (908, (1 : Int)), (909, (1 : Int)), (910, (1 : Int)), (940, (1 : Int)), (941, (1 : Int)), (942, (1 : Int)), (972, (1 : Int)), (1004, (1 : Int)), (1005, (1 : Int)), (1006, (1 : Int)), (1036, (1 : Int)), (1068, (1 : Int))], none, some (59 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part12, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part12,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part13 : List Erdos1011Row := [⟨[(5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int)), (361, (1 : Int)), (392, (1 : Int)), (393, (1 : Int)), (404, (1 : Int)), (406, (1 : Int)), (408, (1 : Int)), (424, (1 : Int)), (425, (1 : Int)), (436, (1 : Int)), (438, (1 : Int)), (440, (1 : Int)), (456, (1 : Int)), (457, (1 : Int)), (468, (1 : Int)), (470, (1 : Int)), (472, (1 : Int)), (488, (1 : Int)), (489, (1 : Int)), (500, (1 : Int)), (502, (1 : Int)), (504, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (532, (1 : Int)), (534, (1 : Int)), (536, (1 : Int)), (552, (1 : Int)), (553, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (584, (1 : Int)), (596, (1 : Int)), (617, (1 : Int)), (648, (1 : Int)), (649, (1 : Int)), (660, (1 : Int)), (662, (1 : Int)), (664, (1 : Int)), (680, (1 : Int)), (681, (1 : Int)), (692, (1 : Int)), (694, (1 : Int)), (696, (1 : Int)), (712, (1 : Int)), (713, (1 : Int)), (724, (1 : Int)), (726, (1 : Int)), (728, (1 : Int)), (744, (1 : Int)), (745, (1 : Int)), (756, (1 : Int)), (758, (1 : Int)), (760, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (788, (1 : Int)), (790, (1 : Int)), (792, (1 : Int)), (808, (1 : Int)), (809, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (840, (1 : Int)), (852, (1 : Int)), (873, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (916, (1 : Int)), (918, (1 : Int)), (920, (1 : Int)), (936, (1 : Int)), (937, (1 : Int)), (948, (1 : Int)), (950, (1 : Int)), (952, (1 : Int)), (968, (1 : Int)), (980, (1 : Int)), (1000, (1 : Int)), (1001, (1 : Int)), (1012, (1 : Int)), (1014, (1 : Int)), (1016, (1 : Int)), (1032, (1 : Int)), (1044, (1 : Int)), (1064, (1 : Int)), (1076, (1 : Int))], none, some (94 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part13, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part13,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 2, 1, 2, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse26 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part0 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part1 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part2 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part3 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part4 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part5 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part6 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part7 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part8 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part9 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part10 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part11 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part12 ++ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part13)))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part0 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part1 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part2 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part3 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part4 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part5 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part6 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part7 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part8 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part9 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part10 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part11 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part12 ++ erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part13))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part12_sub r h
  exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_part13_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R509J229t3_sparse26_subset
end ProofLab.Erdos1011N41
