import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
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
    ⟨[(15, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part0_eq : erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 1021 229 2) [0, 36, 64, 85, 86, 87, 150, 160, 163, 185, 191, 216, 222, 262, 273, 274, 304, 310, 350, 351, 361, 362, 407, 408] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part1 : List Erdos1011Row := [⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(420, (1 : Int)), (68, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part1_eq : erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 1021 229 2) [418, 457, 458, 486, 487, 504, 506, 528, 539, 544, 549, 550, 553, 579, 581, 593, 597, 604, 608, 612, 636, 638, 640, 650] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part2 : List Erdos1011Row := [⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(484, (1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part2_eq : erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 1021 229 2) [654, 661, 665, 668, 710, 711, 713, 716, 733, 739, 740, 751, 762, 763, 787, 789, 791, 801, 805, 812, 816, 819, 861, 862] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part3 : List Erdos1011Row := [⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part3_eq : erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 1021 229 2) [864, 867, 884, 891, 902, 907, 913, 955, 956, 961, 977, 978, 984, 985, 995, 996, 1001, 1006, 1057, 1058, 1068, 1069, 1074, 1075] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part4 : List Erdos1011Row := [⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part4_eq : erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 1021 229 2) [1084, 1090, 1096, 1099, 1101, 1125, 1129, 1132, 1139, 1143, 1150, 1154, 1158, 1159, 1180, 1182, 1184, 1186, 1192, 1196, 1198, 1200, 1203, 1207] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part5 : List Erdos1011Row := [⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part5_eq : erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 1021 229 2) [1211, 1256, 1259, 1267, 1278, 1285, 1296, 1302, 1307, 1310, 1331, 1333, 1335, 1337, 1343, 1347, 1349, 1351, 1354, 1362, 1407, 1410, 1413, 1429] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part6 : List Erdos1011Row := [⟨[(59, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part6_eq : erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 1021 229 2) [1436, 1447, 1453, 1501, 1502, 1507, 1523, 1524, 1530, 1531, 1535, 1541, 1547, 1601, 1612, 1623, 1625, 1644, 1649, 1651, 1652, 1653, 1654, 1660] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part7 : List Erdos1011Row := [⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part7_eq : erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 1021 229 2) [1662, 1663, 1664, 1665, 1668, 1714, 1719, 1720, 1736, 1742, 1743, 1754, 1760, 1807, 1813, 1814, 1829, 1836, 1847, 1854, 1858, 1908, 1909, 1919] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part8 : List Erdos1011Row := [⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(110, (2 : Int)), (118, (2 : Int)), (329, (2 : Int)), (358, (2 : Int)), (366, (2 : Int)), (374, (2 : Int)), (614, (2 : Int)), (622, (2 : Int)), (630, (2 : Int)), (870, (2 : Int)), (878, (2 : Int)), (886, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-32 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part8_eq : erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part8 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 1021 229 2) [1963, 1969, 1970, 1985, 1992, 2003, 2009, 2010, 2064, 2065, 2075, 2076, 2125, 2127, 2136, 2138, 2202, 2384, 2385, 2386, 2387, 2388, 2389, 2390] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part8, r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part9 : List Erdos1011Row := [⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part9_eq : erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part9 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 1021 229 2) [2391, 2392, 2393] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part9, r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part10 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int)), (376, (1 : Int)), (404, (1 : Int)), (406, (1 : Int)), (408, (1 : Int)), (436, (1 : Int)), (438, (1 : Int)), (440, (1 : Int)), (468, (1 : Int)), (470, (1 : Int)), (472, (1 : Int)), (500, (1 : Int)), (502, (1 : Int)), (504, (1 : Int)), (532, (1 : Int)), (534, (1 : Int)), (536, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (596, (1 : Int)), (632, (1 : Int)), (660, (1 : Int)), (662, (1 : Int)), (664, (1 : Int)), (692, (1 : Int)), (694, (1 : Int)), (696, (1 : Int)), (724, (1 : Int)), (726, (1 : Int)), (728, (1 : Int)), (756, (1 : Int)), (758, (1 : Int)), (760, (1 : Int)), (788, (1 : Int)), (790, (1 : Int)), (792, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (852, (1 : Int)), (888, (1 : Int)), (916, (1 : Int)), (918, (1 : Int)), (920, (1 : Int)), (948, (1 : Int)), (950, (1 : Int)), (952, (1 : Int)), (980, (1 : Int)), (1012, (1 : Int)), (1014, (1 : Int)), (1016, (1 : Int)), (1044, (1 : Int)), (1076, (1 : Int))], none, some (59 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part10, r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part10,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part11 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int)), (238, (1 : Int)), (270, (1 : Int)), (302, (1 : Int)), (334, (1 : Int)), (365, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (428, (1 : Int)), (429, (1 : Int)), (430, (1 : Int)), (460, (1 : Int)), (461, (1 : Int)), (462, (1 : Int)), (492, (1 : Int)), (493, (1 : Int)), (494, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (556, (1 : Int)), (557, (1 : Int)), (558, (1 : Int)), (588, (1 : Int)), (621, (1 : Int)), (652, (1 : Int)), (653, (1 : Int)), (654, (1 : Int)), (684, (1 : Int)), (685, (1 : Int)), (686, (1 : Int)), (716, (1 : Int)), (717, (1 : Int)), (718, (1 : Int)), (748, (1 : Int)), (749, (1 : Int)), (750, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (812, (1 : Int)), (813, (1 : Int)), (814, (1 : Int)), (844, (1 : Int)), (877, (1 : Int)), (908, (1 : Int)), (909, (1 : Int)), (910, (1 : Int)), (940, (1 : Int)), (941, (1 : Int)), (942, (1 : Int)), (972, (1 : Int)), (1004, (1 : Int)), (1005, (1 : Int)), (1006, (1 : Int)), (1036, (1 : Int)), (1068, (1 : Int))], none, some (59 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part11, r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part11,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part0 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part1 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part2 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part3 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part4 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part5 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part6 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part7 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part8 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part9 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part10 ++ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part11)))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2, r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part0 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part1 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part2 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part3 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part4 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part5 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part6 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part7 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part8 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part9 ++ (erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part10 ++ erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part11))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part10_sub r h
  exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_part11_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R1021J229t2_sparse2_subset
end ProofLab.Erdos1011N41
