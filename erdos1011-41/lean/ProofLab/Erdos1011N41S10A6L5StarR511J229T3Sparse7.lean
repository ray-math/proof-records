import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (79, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(68, (1 : Int)), (79, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part0_eq : erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 3) [0, 3, 4, 8, 40, 64, 85, 86, 87, 134, 139, 175, 181, 206, 212, 213, 252, 264, 265, 294, 300, 340, 353, 398] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part1 : List Erdos1011Row := [⟨[(46, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part1_eq : erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 3) [410, 446, 447, 451, 477, 496, 523, 528, 543, 558, 562, 569, 571, 579, 585, 592, 598, 614, 619, 626, 628, 636, 644, 651] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part2 : List Erdos1011Row := [⟨[(28, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (488, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part2_eq : erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 3) [655, 656, 683, 688, 701, 703, 715, 716, 725, 734, 747, 765, 770, 772, 777, 779, 787, 795, 798, 802, 809, 834, 839, 852] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part3 : List Erdos1011Row := [⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part3_eq : erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 3) [854, 866, 876, 885, 903, 928, 933, 946, 948, 960, 970, 981, 991, 1031, 1043, 1053, 1061, 1066, 1085, 1099, 1110, 1130, 1141, 1142] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part3, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part4 : List Erdos1011Row := [⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part4_eq : erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part4 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 3) [1144, 1152, 1158, 1159, 1160, 1162, 1164, 1166, 1193, 1195, 1205, 1216, 1250, 1252, 1262, 1275, 1314, 1317, 1342, 1363, 1413, 1424, 1465, 1468] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part4, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part5 : List Erdos1011Row := [⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(878, (1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part5_eq : erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 3) [1493, 1510, 1559, 1562, 1586, 1604, 1635, 1641, 1657, 1669, 1673, 1692, 1711, 1736, 1757, 1767, 1773, 1777, 1782, 1788, 1792, 1798, 1799, 1800] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part5, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part6 : List Erdos1011Row := [⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(886, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part6_eq : erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part6 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 3) [1802, 1806, 1808, 1809, 1810, 1811, 1813, 1818, 1843, 1851, 1863, 1867, 1879, 1892, 1900, 1911, 1937, 1945, 1957, 1961, 1973, 1983, 1991, 2005] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part6, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part7 : List Erdos1011Row := [⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part7_eq : erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 3) [2043, 2055, 2056, 2059, 2064, 2073, 2079, 2096, 2111, 2124, 2141, 2175, 2181, 2193, 2197, 2209, 2222, 2227, 2239, 2282, 2291, 2295, 2300, 2311] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part7, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part8 : List Erdos1011Row := [⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(329, (2 : Int)), (585, (2 : Int)), (614, (2 : Int)), (620, (2 : Int)), (622, (2 : Int)), (628, (2 : Int)), (630, (2 : Int)), (713, (2 : Int)), (777, (2 : Int)), (809, (2 : Int)), (837, (2 : Int)), (840, (2 : Int)), (841, (4 : Int)), (845, (2 : Int)), (856, (2 : Int)), (868, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (878, (2 : Int)), (884, (2 : Int)), (886, (2 : Int)), (969, (2 : Int)), (1033, (2 : Int)), (1065, (2 : Int)), (1093, (2 : Int)), (1096, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-4 : Int)⟩,
    ⟨[(329, (1 : Int)), (585, (1 : Int)), (614, (2 : Int)), (620, (2 : Int)), (622, (2 : Int)), (628, (2 : Int)), (630, (2 : Int)), (713, (1 : Int)), (777, (1 : Int)), (809, (1 : Int)), (837, (1 : Int)), (840, (1 : Int)), (841, (3 : Int)), (845, (1 : Int)), (856, (1 : Int)), (868, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (878, (2 : Int)), (884, (2 : Int)), (886, (2 : Int)), (969, (1 : Int)), (1033, (1 : Int)), (1065, (1 : Int)), (1093, (1 : Int)), (1096, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-14 : Int)⟩,
    ⟨[(614, (2 : Int)), (620, (2 : Int)), (622, (2 : Int)), (628, (2 : Int)), (630, (2 : Int)), (841, (2 : Int)), (868, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (878, (2 : Int)), (884, (2 : Int)), (886, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-24 : Int)⟩,
    ⟨[(329, (2 : Int)), (585, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (628, (1 : Int)), (713, (2 : Int)), (777, (2 : Int)), (809, (2 : Int)), (837, (2 : Int)), (840, (2 : Int)), (841, (4 : Int)), (845, (1 : Int)), (856, (1 : Int)), (868, (1 : Int)), (969, (1 : Int)), (1033, (1 : Int)), (1065, (1 : Int)), (1093, (1 : Int)), (1096, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part8_eq : erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part8 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 3) [2315, 2332, 2347, 2360, 2363, 2377, 2421, 2433, 2453, 2457, 2474, 2489, 2505, 2521, 2546, 2547, 2578, 2582, 2603, 2608, 2672, 2673, 2674, 2693] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part8, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part9 : List Erdos1011Row := [⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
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
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part9_eq : erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part9 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 3) [2854, 2855, 2856, 2857, 2858, 2859, 2860, 2861, 2862, 2863] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part9, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part10 : List Erdos1011Row := [⟨[(1636, (1 : Int)), (1637, (1 : Int)), (1638, (1 : Int)), (1640, (1 : Int)), (1641, (1 : Int)), (1644, (1 : Int)), (1645, (1 : Int)), (1646, (1 : Int)), (1652, (1 : Int)), (1654, (1 : Int)), (1656, (1 : Int)), (1668, (1 : Int)), (1669, (1 : Int)), (1670, (1 : Int)), (1672, (1 : Int)), (1673, (1 : Int)), (1676, (1 : Int)), (1677, (1 : Int)), (1678, (1 : Int)), (1684, (1 : Int)), (1686, (1 : Int)), (1688, (1 : Int)), (1700, (1 : Int)), (1701, (1 : Int)), (1702, (1 : Int)), (1704, (1 : Int)), (1705, (1 : Int)), (1708, (1 : Int)), (1709, (1 : Int)), (1710, (1 : Int)), (1716, (1 : Int)), (1718, (1 : Int)), (1720, (1 : Int)), (1732, (1 : Int)), (1733, (1 : Int)), (1734, (1 : Int)), (1736, (1 : Int)), (1737, (1 : Int)), (1740, (1 : Int)), (1741, (1 : Int)), (1742, (1 : Int)), (1748, (1 : Int)), (1750, (1 : Int)), (1752, (1 : Int)), (1764, (1 : Int)), (1765, (1 : Int)), (1766, (1 : Int)), (1768, (1 : Int)), (1769, (1 : Int)), (1772, (1 : Int)), (1773, (1 : Int)), (1774, (1 : Int)), (1780, (1 : Int)), (1782, (1 : Int)), (1784, (1 : Int)), (1796, (1 : Int)), (1797, (1 : Int)), (1798, (1 : Int)), (1800, (1 : Int)), (1801, (1 : Int)), (1804, (1 : Int)), (1805, (1 : Int)), (1806, (1 : Int)), (1812, (1 : Int)), (1814, (1 : Int)), (1816, (1 : Int)), (1828, (1 : Int)), (1829, (1 : Int)), (1830, (1 : Int)), (1832, (1 : Int)), (1833, (1 : Int)), (1836, (1 : Int)), (1837, (1 : Int)), (1838, (1 : Int)), (1844, (1 : Int)), (1846, (1 : Int)), (1848, (1 : Int)), (1860, (1 : Int)), (1861, (1 : Int)), (1862, (1 : Int)), (1864, (1 : Int)), (1865, (1 : Int)), (1868, (1 : Int)), (1869, (1 : Int)), (1870, (1 : Int)), (1876, (1 : Int)), (1878, (1 : Int)), (1880, (1 : Int)), (1892, (1 : Int)), (1893, (1 : Int)), (1894, (1 : Int)), (1896, (1 : Int)), (1897, (1 : Int)), (1900, (1 : Int)), (1901, (1 : Int)), (1902, (1 : Int)), (1908, (1 : Int)), (1910, (1 : Int)), (1912, (1 : Int)), (1924, (1 : Int)), (1925, (1 : Int)), (1926, (1 : Int)), (1928, (1 : Int)), (1929, (1 : Int)), (1932, (1 : Int)), (1933, (1 : Int)), (1934, (1 : Int)), (1940, (1 : Int)), (1942, (1 : Int)), (1944, (1 : Int)), (1956, (1 : Int)), (1957, (1 : Int)), (1958, (1 : Int)), (1960, (1 : Int)), (1961, (1 : Int)), (1964, (1 : Int)), (1965, (1 : Int)), (1966, (1 : Int)), (1972, (1 : Int)), (1974, (1 : Int)), (1976, (1 : Int)), (1988, (1 : Int)), (1989, (1 : Int)), (1990, (1 : Int)), (1992, (1 : Int)), (1993, (1 : Int)), (1996, (1 : Int)), (1997, (1 : Int)), (1998, (1 : Int)), (2004, (1 : Int)), (2006, (1 : Int)), (2008, (1 : Int)), (2020, (1 : Int)), (2021, (1 : Int)), (2022, (1 : Int)), (2024, (1 : Int)), (2025, (1 : Int)), (2028, (1 : Int)), (2029, (1 : Int)), (2030, (1 : Int)), (2036, (1 : Int)), (2038, (1 : Int)), (2040, (1 : Int)), (2052, (1 : Int)), (2053, (1 : Int)), (2054, (1 : Int)), (2056, (1 : Int)), (2057, (1 : Int)), (2060, (1 : Int)), (2061, (1 : Int)), (2062, (1 : Int)), (2068, (1 : Int)), (2070, (1 : Int)), (2072, (1 : Int)), (2084, (1 : Int)), (2085, (1 : Int)), (2086, (1 : Int)), (2088, (1 : Int)), (2089, (1 : Int)), (2092, (1 : Int)), (2093, (1 : Int)), (2094, (1 : Int)), (2100, (1 : Int)), (2102, (1 : Int)), (2104, (1 : Int)), (2116, (1 : Int)), (2117, (1 : Int)), (2118, (1 : Int)), (2120, (1 : Int)), (2124, (1 : Int)), (2132, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1814, (1 : Int)), (790, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1870, (1 : Int)), (846, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1878, (1 : Int)), (854, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1896, (1 : Int)), (872, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1897, (1 : Int)), (873, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1912, (1 : Int)), (888, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part10_eq : erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part10 = erdos1011LPSelectRows (coverPreRows 10 5 511 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 511)) [0, 19, 21, 30, 32, 41, 43, 52, 54, 63, 65, 74, 76, 85, 87, 92, 93, 95, 99, 103, 104, 105, 106, 107] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part10, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part10_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part11 : List Erdos1011Row := [⟨[(1940, (1 : Int)), (916, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1961, (1 : Int)), (937, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1965, (1 : Int)), (941, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1992, (1 : Int)), (968, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1993, (1 : Int)), (969, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1996, (1 : Int)), (972, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1997, (1 : Int)), (973, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1998, (1 : Int)), (974, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2006, (1 : Int)), (982, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2008, (1 : Int)), (984, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2024, (1 : Int)), (1000, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2028, (1 : Int)), (1004, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2030, (1 : Int)), (1006, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part11_eq : erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part11 = erdos1011LPSelectRows (coverPreRows 10 5 511 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 511)) [108, 109, 110, 114, 115, 116, 117, 118, 119, 120, 121, 125, 126, 127, 128, 129, 130, 131, 132, 136, 137, 138, 139, 140] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part11, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part11_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part12 : List Erdos1011Row := [⟨[(2036, (1 : Int)), (1012, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2038, (1 : Int)), (1014, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2056, (1 : Int)), (1032, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2057, (1 : Int)), (1033, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2060, (1 : Int)), (1036, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2061, (1 : Int)), (1037, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2062, (1 : Int)), (1038, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2068, (1 : Int)), (1044, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2070, (1 : Int)), (1046, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2072, (1 : Int)), (1048, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2088, (1 : Int)), (1064, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2089, (1 : Int)), (1065, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2093, (1 : Int)), (1069, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2094, (1 : Int)), (1070, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2102, (1 : Int)), (1078, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2104, (1 : Int)), (1080, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2120, (1 : Int)), (1096, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2124, (1 : Int)), (1100, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2132, (1 : Int)), (1108, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part12_eq : erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part12 = erdos1011LPSelectRows (coverPreRows 10 5 511 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 511)) [141, 142, 143, 147, 148, 149, 150, 151, 152, 153, 154, 158, 159, 160, 161, 162, 163, 164, 165, 169, 170, 171] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part12, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part12_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part13 : List Erdos1011Row := [⟨[(1645, (-1 : Int)), (1670, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1686, (-1 : Int)), (1702, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1734, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1750, (-1 : Int)), (1766, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1782, (-1 : Int)), (1798, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1814, (-1 : Int)), (1830, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1846, (-1 : Int)), (1862, (-1 : Int)), (1868, (-1 : Int)), (1869, (-1 : Int)), (1870, (-1 : Int)), (1878, (-1 : Int)), (1893, (-1 : Int)), (1896, (-1 : Int)), (1897, (-1 : Int)), (1901, (-1 : Int)), (1912, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1940, (-1 : Int)), (1942, (-1 : Int)), (1944, (-1 : Int)), (1956, (-1 : Int)), (1957, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1961, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (1988, (-1 : Int)), (1989, (-1 : Int)), (1990, (-1 : Int)), (1992, (-1 : Int)), (1993, (-1 : Int)), (1996, (-1 : Int)), (1997, (-1 : Int)), (1998, (-1 : Int)), (2004, (-1 : Int)), (2006, (-1 : Int)), (2008, (-1 : Int)), (2020, (-1 : Int)), (2021, (-1 : Int)), (2022, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2036, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2068, (-1 : Int)), (2070, (-1 : Int)), (2072, (-1 : Int)), (2084, (-1 : Int)), (2085, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2089, (-1 : Int)), (2092, (-1 : Int)), (2093, (-1 : Int)), (2094, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2116, (-1 : Int)), (2117, (-1 : Int)), (2118, (-1 : Int)), (2120, (-1 : Int)), (2124, (-1 : Int)), (2132, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (38, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int)), (376, (1 : Int)), (404, (1 : Int)), (406, (1 : Int)), (408, (1 : Int)), (436, (1 : Int)), (438, (1 : Int)), (440, (1 : Int)), (468, (1 : Int)), (470, (1 : Int)), (472, (1 : Int)), (500, (1 : Int)), (502, (1 : Int)), (504, (1 : Int)), (532, (1 : Int)), (534, (1 : Int)), (536, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (596, (1 : Int)), (598, (1 : Int)), (600, (1 : Int))], none, some (28 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part13, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part13,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 0, 1, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part14 : List Erdos1011Row := [⟨[(1646, (-1 : Int)), (1678, (-1 : Int)), (1710, (-1 : Int)), (1742, (-1 : Int)), (1774, (-1 : Int)), (1806, (-1 : Int)), (1838, (-1 : Int)), (1870, (-1 : Int)), (1900, (-1 : Int)), (1901, (-1 : Int)), (1902, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1996, (-1 : Int)), (1997, (-1 : Int)), (1998, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2092, (-1 : Int)), (2093, (-1 : Int)), (2094, (-1 : Int)), (2124, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (9, (-1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (29, (-1 : Int)), (48, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (69, (-1 : Int)), (79, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int)), (238, (1 : Int)), (270, (1 : Int)), (302, (1 : Int)), (334, (1 : Int)), (365, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (428, (1 : Int)), (429, (1 : Int)), (430, (1 : Int)), (460, (1 : Int)), (461, (1 : Int)), (462, (1 : Int)), (492, (1 : Int)), (493, (1 : Int)), (494, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (556, (1 : Int)), (557, (1 : Int)), (558, (1 : Int)), (588, (1 : Int)), (589, (1 : Int)), (590, (1 : Int))], none, some (28 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part14_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part14, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part14,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 0, 1, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part15 : List Erdos1011Row := [⟨[(1645, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1868, (-1 : Int)), (1869, (-1 : Int)), (1870, (-1 : Int)), (1901, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1996, (-1 : Int)), (1997, (-1 : Int)), (1998, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2092, (-1 : Int)), (2093, (-1 : Int)), (2094, (-1 : Int)), (2124, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int)), (238, (1 : Int)), (270, (1 : Int)), (302, (1 : Int)), (334, (1 : Int)), (365, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (428, (1 : Int)), (429, (1 : Int)), (430, (1 : Int)), (460, (1 : Int)), (461, (1 : Int)), (462, (1 : Int)), (492, (1 : Int)), (493, (1 : Int)), (494, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (556, (1 : Int)), (557, (1 : Int)), (558, (1 : Int)), (588, (1 : Int)), (589, (1 : Int)), (590, (1 : Int))], none, some (28 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part15_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part15, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part15,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part16 : List Erdos1011Row := [⟨[(1656, (-1 : Int)), (1670, (-1 : Int)), (1678, (-1 : Int)), (1684, (-1 : Int)), (1686, (-1 : Int)), (1688, (-1 : Int)), (1702, (-1 : Int)), (1710, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1734, (-1 : Int)), (1742, (-1 : Int)), (1748, (-1 : Int)), (1750, (-1 : Int)), (1752, (-1 : Int)), (1766, (-1 : Int)), (1774, (-1 : Int)), (1780, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1798, (-1 : Int)), (1806, (-1 : Int)), (1812, (-1 : Int)), (1814, (-1 : Int)), (1816, (-1 : Int)), (1830, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1862, (-1 : Int)), (1870, (-1 : Int)), (1876, (-1 : Int)), (1878, (-1 : Int)), (1880, (-1 : Int)), (1893, (-1 : Int)), (1896, (-1 : Int)), (1897, (-1 : Int)), (1901, (-1 : Int)), (1912, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1940, (-1 : Int)), (1942, (-1 : Int)), (1944, (-1 : Int)), (1956, (-1 : Int)), (1957, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1961, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (1988, (-1 : Int)), (1989, (-1 : Int)), (1990, (-1 : Int)), (1992, (-1 : Int)), (1993, (-1 : Int)), (1996, (-1 : Int)), (1997, (-1 : Int)), (1998, (-1 : Int)), (2004, (-1 : Int)), (2006, (-1 : Int)), (2008, (-1 : Int)), (2020, (-1 : Int)), (2021, (-1 : Int)), (2022, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2036, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2068, (-1 : Int)), (2070, (-1 : Int)), (2072, (-1 : Int)), (2084, (-1 : Int)), (2085, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2089, (-1 : Int)), (2092, (-1 : Int)), (2093, (-1 : Int)), (2094, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2116, (-1 : Int)), (2117, (-1 : Int)), (2118, (-1 : Int)), (2120, (-1 : Int)), (2124, (-1 : Int)), (2132, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (39, (-1 : Int)), (48, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int)), (238, (1 : Int)), (270, (1 : Int)), (302, (1 : Int)), (334, (1 : Int)), (365, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (428, (1 : Int)), (429, (1 : Int)), (430, (1 : Int)), (460, (1 : Int)), (461, (1 : Int)), (462, (1 : Int)), (492, (1 : Int)), (493, (1 : Int)), (494, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (556, (1 : Int)), (557, (1 : Int)), (558, (1 : Int)), (588, (1 : Int)), (589, (1 : Int)), (590, (1 : Int))], none, some (28 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part16_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part16, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part16,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 0, 1, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part17 : List Erdos1011Row := [⟨[(1654, (-1 : Int)), (1686, (-1 : Int)), (1718, (-1 : Int)), (1750, (-1 : Int)), (1782, (-1 : Int)), (1814, (-1 : Int)), (1846, (-1 : Int)), (1878, (-1 : Int)), (1896, (-1 : Int)), (1897, (-1 : Int)), (1908, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1940, (-1 : Int)), (1942, (-1 : Int)), (1944, (-1 : Int)), (1960, (-1 : Int)), (1961, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (1992, (-1 : Int)), (1993, (-1 : Int)), (2004, (-1 : Int)), (2006, (-1 : Int)), (2008, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2036, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2068, (-1 : Int)), (2070, (-1 : Int)), (2072, (-1 : Int)), (2088, (-1 : Int)), (2089, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2120, (-1 : Int)), (2132, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (24, (-1 : Int)), (38, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (69, (-1 : Int)), (79, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int)), (361, (1 : Int)), (392, (1 : Int)), (393, (1 : Int)), (404, (1 : Int)), (406, (1 : Int)), (408, (1 : Int)), (424, (1 : Int)), (425, (1 : Int)), (436, (1 : Int)), (438, (1 : Int)), (440, (1 : Int)), (456, (1 : Int)), (457, (1 : Int)), (468, (1 : Int)), (470, (1 : Int)), (472, (1 : Int)), (488, (1 : Int)), (489, (1 : Int)), (500, (1 : Int)), (502, (1 : Int)), (504, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (532, (1 : Int)), (534, (1 : Int)), (536, (1 : Int)), (552, (1 : Int)), (553, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (584, (1 : Int)), (585, (1 : Int)), (596, (1 : Int)), (598, (1 : Int)), (600, (1 : Int))], none, some (42 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part17_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part17, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part17,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 0, 0, 0, 1, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part18 : List Erdos1011Row := [⟨[(1641, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1684, (-1 : Int)), (1686, (-1 : Int)), (1688, (-1 : Int)), (1704, (-1 : Int)), (1705, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1736, (-1 : Int)), (1737, (-1 : Int)), (1748, (-1 : Int)), (1750, (-1 : Int)), (1752, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1780, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1812, (-1 : Int)), (1814, (-1 : Int)), (1816, (-1 : Int)), (1832, (-1 : Int)), (1833, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1864, (-1 : Int)), (1865, (-1 : Int)), (1876, (-1 : Int)), (1878, (-1 : Int)), (1880, (-1 : Int)), (1897, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1940, (-1 : Int)), (1942, (-1 : Int)), (1944, (-1 : Int)), (1960, (-1 : Int)), (1961, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (1992, (-1 : Int)), (1993, (-1 : Int)), (2004, (-1 : Int)), (2006, (-1 : Int)), (2008, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2036, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2068, (-1 : Int)), (2070, (-1 : Int)), (2072, (-1 : Int)), (2088, (-1 : Int)), (2089, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2120, (-1 : Int)), (2132, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int)), (361, (1 : Int)), (392, (1 : Int)), (393, (1 : Int)), (404, (1 : Int)), (406, (1 : Int)), (408, (1 : Int)), (424, (1 : Int)), (425, (1 : Int)), (436, (1 : Int)), (438, (1 : Int)), (440, (1 : Int)), (456, (1 : Int)), (457, (1 : Int)), (468, (1 : Int)), (470, (1 : Int)), (472, (1 : Int)), (488, (1 : Int)), (489, (1 : Int)), (500, (1 : Int)), (502, (1 : Int)), (504, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (532, (1 : Int)), (534, (1 : Int)), (536, (1 : Int)), (552, (1 : Int)), (553, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (584, (1 : Int)), (585, (1 : Int)), (596, (1 : Int)), (598, (1 : Int)), (600, (1 : Int))], none, some (42 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part18_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part18, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part18,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part0 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part1 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part2 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part3 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part4 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part5 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part6 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part7 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part8 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part9 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part10 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part11 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part12 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part13 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part14 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part15 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part16 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part17 ++ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part18))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part0 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part1 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part2 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part3 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part4 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part5 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part6 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part7 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part8 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part9 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part10 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part11 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part12 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part13 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part14 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part15 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part16 ++ (erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part17 ++ erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part18)))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part17_sub r h
  exact erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_part18_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R511J229t3_sparse7_subset
end ProofLab.Erdos1011N41
