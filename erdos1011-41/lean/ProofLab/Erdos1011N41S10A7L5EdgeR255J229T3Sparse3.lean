import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (198, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (204, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part0_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part0 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [0, 36, 64, 85, 86, 87, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 160, 162, 165, 171, 196, 203, 215, 230] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part0, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part1 : List Erdos1011Row := [⟨[(3, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part1_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part1 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [234, 237, 242, 253, 279, 281, 284, 285, 290, 303, 319, 326, 331, 333, 341, 342, 360, 361, 376, 383, 388, 390, 399, 400] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part1, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part2 : List Erdos1011Row := [⟨[(15, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (364, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (372, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part2_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part2 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [422, 424, 449, 460, 466, 468, 484, 486, 508, 516, 526, 561, 564, 569, 580, 626, 632, 639, 646, 661, 686, 693, 697, 705] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part2, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part3 : List Erdos1011Row := [⟨[(46, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part3_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part3 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [716, 723, 738, 765, 772, 777, 779, 788, 838, 849, 856, 857, 875, 906, 907, 932, 943, 951, 954, 960, 969, 971, 982, 1007] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part3, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part4 : List Erdos1011Row := [⟨[(17, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(646, (1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part4_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part4 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [1009, 1037, 1047, 1063, 1073, 1075, 1089, 1100, 1102, 1121, 1134, 1136, 1142, 1149, 1150, 1152, 1154, 1156, 1167, 1182, 1190, 1195, 1206, 1252] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part4, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part5 : List Erdos1011Row := [⟨[(46, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(724, (1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (59, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(742, (1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(748, (1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part5_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part5 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [1258, 1265, 1272, 1287, 1312, 1319, 1331, 1340, 1349, 1364, 1375, 1376, 1377, 1390, 1398, 1403, 1405, 1414, 1463, 1474, 1482, 1483, 1501, 1532] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part5, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part6 : List Erdos1011Row := [⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part6_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part6 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [1533, 1558, 1569, 1577, 1580, 1586, 1595, 1597, 1608, 1633, 1635, 1663, 1673, 1689, 1699, 1701, 1715, 1726, 1728, 1747, 1759, 1760, 1763, 1764] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part6, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part7 : List Erdos1011Row := [⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part7_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part7 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [1778, 1779, 1792, 1793, 1796, 1797, 1801, 1802, 1857, 1861, 1872, 1887, 1963, 1973, 1984, 1995, 2020, 2049, 2058, 2074, 2086, 2102, 2113, 2134] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part7, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part8 : List Erdos1011Row := [⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part8_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part8 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [2180, 2187, 2191, 2199, 2202, 2217, 2285, 2295, 2310, 2323, 2327, 2350, 2398, 2399, 2427, 2437, 2453, 2465, 2469, 2479, 2492, 2495, 2511, 2537] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part8, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part9 : List Erdos1011Row := [⟨[(15, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1102, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1102, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (1112, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(358, (1 : Int)), (364, (1 : Int)), (372, (1 : Int)), (585, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (628, (1 : Int)), (841, (1 : Int)), (870, (3 : Int)), (876, (3 : Int)), (878, (2 : Int)), (884, (3 : Int)), (886, (2 : Int)), (969, (1 : Int)), (1033, (1 : Int)), (1065, (1 : Int)), (1093, (1 : Int)), (1096, (1 : Int)), (1097, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-9 : Int)⟩,
    ⟨[(358, (1 : Int)), (364, (1 : Int)), (372, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (628, (1 : Int)), (870, (3 : Int)), (876, (3 : Int)), (878, (2 : Int)), (884, (3 : Int)), (886, (2 : Int)), (1097, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part9_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part9 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [2549, 2551, 2568, 2590, 2605, 2627, 2642, 2644, 2664, 2680, 2682, 2708, 2796, 2797, 2954, 2955, 2956, 2957, 2958, 2959, 2963] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part9, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part10 : List Erdos1011Row := [⟨[(1380, (1 : Int)), (1381, (1 : Int)), (1382, (1 : Int)), (1384, (1 : Int)), (1385, (1 : Int)), (1388, (1 : Int)), (1389, (1 : Int)), (1390, (1 : Int)), (1396, (1 : Int)), (1398, (1 : Int)), (1400, (1 : Int)), (1412, (1 : Int)), (1413, (1 : Int)), (1414, (1 : Int)), (1416, (1 : Int)), (1417, (1 : Int)), (1420, (1 : Int)), (1421, (1 : Int)), (1422, (1 : Int)), (1428, (1 : Int)), (1430, (1 : Int)), (1432, (1 : Int)), (1444, (1 : Int)), (1445, (1 : Int)), (1446, (1 : Int)), (1448, (1 : Int)), (1449, (1 : Int)), (1452, (1 : Int)), (1453, (1 : Int)), (1454, (1 : Int)), (1460, (1 : Int)), (1462, (1 : Int)), (1464, (1 : Int)), (1476, (1 : Int)), (1477, (1 : Int)), (1478, (1 : Int)), (1480, (1 : Int)), (1481, (1 : Int)), (1484, (1 : Int)), (1485, (1 : Int)), (1486, (1 : Int)), (1492, (1 : Int)), (1494, (1 : Int)), (1496, (1 : Int)), (1508, (1 : Int)), (1509, (1 : Int)), (1510, (1 : Int)), (1512, (1 : Int)), (1513, (1 : Int)), (1516, (1 : Int)), (1517, (1 : Int)), (1518, (1 : Int)), (1524, (1 : Int)), (1526, (1 : Int)), (1528, (1 : Int)), (1540, (1 : Int)), (1541, (1 : Int)), (1542, (1 : Int)), (1544, (1 : Int)), (1545, (1 : Int)), (1548, (1 : Int)), (1549, (1 : Int)), (1550, (1 : Int)), (1556, (1 : Int)), (1558, (1 : Int)), (1560, (1 : Int)), (1572, (1 : Int)), (1573, (1 : Int)), (1574, (1 : Int)), (1576, (1 : Int)), (1577, (1 : Int)), (1580, (1 : Int)), (1581, (1 : Int)), (1582, (1 : Int)), (1588, (1 : Int)), (1590, (1 : Int)), (1592, (1 : Int)), (1604, (1 : Int)), (1605, (1 : Int)), (1606, (1 : Int)), (1608, (1 : Int)), (1609, (1 : Int)), (1612, (1 : Int)), (1613, (1 : Int)), (1614, (1 : Int)), (1620, (1 : Int)), (1622, (1 : Int)), (1624, (1 : Int)), (1636, (1 : Int)), (1637, (1 : Int)), (1638, (1 : Int)), (1640, (1 : Int)), (1641, (1 : Int)), (1644, (1 : Int)), (1645, (1 : Int)), (1646, (1 : Int)), (1652, (1 : Int)), (1654, (1 : Int)), (1656, (1 : Int)), (1668, (1 : Int)), (1669, (1 : Int)), (1670, (1 : Int)), (1672, (1 : Int)), (1673, (1 : Int)), (1676, (1 : Int)), (1677, (1 : Int)), (1678, (1 : Int)), (1684, (1 : Int)), (1686, (1 : Int)), (1688, (1 : Int)), (1700, (1 : Int)), (1701, (1 : Int)), (1702, (1 : Int)), (1704, (1 : Int)), (1705, (1 : Int)), (1708, (1 : Int)), (1709, (1 : Int)), (1710, (1 : Int)), (1716, (1 : Int)), (1718, (1 : Int)), (1720, (1 : Int)), (1732, (1 : Int)), (1733, (1 : Int)), (1734, (1 : Int)), (1736, (1 : Int)), (1737, (1 : Int)), (1740, (1 : Int)), (1741, (1 : Int)), (1742, (1 : Int)), (1748, (1 : Int)), (1750, (1 : Int)), (1752, (1 : Int)), (1764, (1 : Int)), (1765, (1 : Int)), (1766, (1 : Int)), (1768, (1 : Int)), (1769, (1 : Int)), (1772, (1 : Int)), (1773, (1 : Int)), (1774, (1 : Int)), (1780, (1 : Int)), (1782, (1 : Int)), (1784, (1 : Int)), (1796, (1 : Int)), (1797, (1 : Int)), (1798, (1 : Int)), (1800, (1 : Int)), (1801, (1 : Int)), (1804, (1 : Int)), (1805, (1 : Int)), (1806, (1 : Int)), (1812, (1 : Int)), (1814, (1 : Int)), (1816, (1 : Int)), (1828, (1 : Int)), (1829, (1 : Int)), (1830, (1 : Int)), (1832, (1 : Int)), (1833, (1 : Int)), (1836, (1 : Int)), (1837, (1 : Int)), (1838, (1 : Int)), (1844, (1 : Int)), (1846, (1 : Int)), (1848, (1 : Int)), (1860, (1 : Int)), (1861, (1 : Int)), (1862, (1 : Int)), (1864, (1 : Int)), (1865, (1 : Int)), (1868, (1 : Int)), (1869, (1 : Int)), (1870, (1 : Int)), (1876, (1 : Int)), (1878, (1 : Int)), (1880, (1 : Int)), (1892, (1 : Int)), (1893, (1 : Int)), (1894, (1 : Int)), (1896, (1 : Int)), (1897, (1 : Int)), (1900, (1 : Int)), (1901, (1 : Int)), (1902, (1 : Int)), (1908, (1 : Int)), (1910, (1 : Int)), (1912, (1 : Int)), (1924, (1 : Int)), (1925, (1 : Int)), (1926, (1 : Int)), (1928, (1 : Int)), (1929, (1 : Int)), (1932, (1 : Int)), (1933, (1 : Int)), (1934, (1 : Int)), (1940, (1 : Int)), (1942, (1 : Int)), (1944, (1 : Int)), (1956, (1 : Int)), (1957, (1 : Int)), (1958, (1 : Int)), (1960, (1 : Int)), (1961, (1 : Int)), (1964, (1 : Int)), (1965, (1 : Int)), (1966, (1 : Int)), (1972, (1 : Int)), (1974, (1 : Int)), (1976, (1 : Int)), (1988, (1 : Int)), (1989, (1 : Int)), (1990, (1 : Int)), (1992, (1 : Int)), (1993, (1 : Int)), (1996, (1 : Int)), (1997, (1 : Int)), (1998, (1 : Int)), (2004, (1 : Int)), (2006, (1 : Int)), (2008, (1 : Int)), (2020, (1 : Int)), (2021, (1 : Int)), (2022, (1 : Int)), (2024, (1 : Int)), (2025, (1 : Int)), (2028, (1 : Int)), (2029, (1 : Int)), (2030, (1 : Int)), (2036, (1 : Int)), (2038, (1 : Int)), (2040, (1 : Int)), (2052, (1 : Int)), (2053, (1 : Int)), (2054, (1 : Int)), (2056, (1 : Int)), (2057, (1 : Int)), (2060, (1 : Int)), (2061, (1 : Int)), (2062, (1 : Int)), (2068, (1 : Int)), (2070, (1 : Int)), (2072, (1 : Int)), (2084, (1 : Int)), (2085, (1 : Int)), (2086, (1 : Int)), (2088, (1 : Int)), (2089, (1 : Int)), (2092, (1 : Int)), (2093, (1 : Int)), (2094, (1 : Int)), (2100, (1 : Int)), (2102, (1 : Int)), (2104, (1 : Int)), (2116, (1 : Int)), (2117, (1 : Int)), (2118, (1 : Int)), (2120, (1 : Int)), (2121, (1 : Int)), (2124, (1 : Int)), (2125, (1 : Int)), (2126, (1 : Int)), (2132, (1 : Int)), (2134, (1 : Int)), (2136, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(1421, (1 : Int)), (397, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1422, (1 : Int)), (398, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1430, (1 : Int)), (406, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1454, (1 : Int)), (430, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1460, (1 : Int)), (436, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1462, (1 : Int)), (438, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1464, (1 : Int)), (440, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1478, (1 : Int)), (454, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1484, (1 : Int)), (460, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1485, (1 : Int)), (461, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1486, (1 : Int)), (462, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1492, (1 : Int)), (468, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1494, (1 : Int)), (470, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1496, (1 : Int)), (472, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1516, (1 : Int)), (492, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1517, (1 : Int)), (493, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1518, (1 : Int)), (494, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1526, (1 : Int)), (502, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1548, (1 : Int)), (524, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1549, (1 : Int)), (525, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1558, (1 : Int)), (534, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1574, (1 : Int)), (550, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part10_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part10 = erdos1011LPSelectRows (coverPreRows 10 5 255 3 (erdos1011CapUniverse 10 5 7) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 7 255)) [0, 18, 19, 21, 30, 31, 32, 33, 36, 39, 40, 41, 42, 43, 44, 50, 51, 52, 54, 61, 62, 63, 65, 69] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part10, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part10_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part11 : List Erdos1011Row := [⟨[(1580, (1 : Int)), (556, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1581, (1 : Int)), (557, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1588, (1 : Int)), (564, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1592, (1 : Int)), (568, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1606, (1 : Int)), (582, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1612, (1 : Int)), (588, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1613, (1 : Int)), (589, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1614, (1 : Int)), (590, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1620, (1 : Int)), (596, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1622, (1 : Int)), (598, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1624, (1 : Int)), (600, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1716, (1 : Int)), (692, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1734, (1 : Int)), (710, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1740, (1 : Int)), (716, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part11_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part11 = erdos1011LPSelectRows (coverPreRows 10 5 255 3 (erdos1011CapUniverse 10 5 7) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 7 255)) [72, 73, 74, 75, 76, 77, 80, 83, 84, 85, 86, 87, 88, 106, 107, 109, 118, 119, 120, 121, 124, 127, 128, 129] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part11, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part11_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part12 : List Erdos1011Row := [⟨[(1748, (1 : Int)), (724, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1772, (1 : Int)), (748, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1804, (1 : Int)), (780, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1814, (1 : Int)), (790, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1830, (1 : Int)), (806, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1836, (1 : Int)), (812, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1837, (1 : Int)), (813, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1844, (1 : Int)), (820, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1848, (1 : Int)), (824, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1862, (1 : Int)), (838, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1868, (1 : Int)), (844, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1869, (1 : Int)), (845, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1870, (1 : Int)), (846, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1876, (1 : Int)), (852, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1878, (1 : Int)), (854, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part12_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part12 = erdos1011LPSelectRows (coverPreRows 10 5 255 3 (erdos1011CapUniverse 10 5 7) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 7 255)) [130, 131, 132, 138, 139, 140, 142, 149, 150, 151, 153, 157, 160, 161, 162, 163, 164, 165, 168, 171, 172, 173, 174, 175] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part12, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part12_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part13 : List Erdos1011Row := [⟨[(1880, (1 : Int)), (856, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1990, (1 : Int)), (966, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1996, (1 : Int)), (972, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1997, (1 : Int)), (973, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1998, (1 : Int)), (974, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2006, (1 : Int)), (982, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2008, (1 : Int)), (984, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2028, (1 : Int)), (1004, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2030, (1 : Int)), (1006, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2038, (1 : Int)), (1014, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2060, (1 : Int)), (1036, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2061, (1 : Int)), (1037, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2062, (1 : Int)), (1038, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2070, (1 : Int)), (1046, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2086, (1 : Int)), (1062, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part13_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part13 = erdos1011LPSelectRows (coverPreRows 10 5 255 3 (erdos1011CapUniverse 10 5 7) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 7 255)) [176, 194, 195, 197, 206, 207, 208, 209, 212, 215, 216, 217, 218, 219, 220, 226, 227, 228, 230, 237, 238, 239, 241, 245] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part13, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part13_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part14 : List Erdos1011Row := [⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2093, (1 : Int)), (1069, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2094, (1 : Int)), (1070, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2102, (1 : Int)), (1078, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2104, (1 : Int)), (1080, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2118, (1 : Int)), (1094, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2124, (1 : Int)), (1100, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2125, (1 : Int)), (1101, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2126, (1 : Int)), (1102, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2132, (1 : Int)), (1108, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2134, (1 : Int)), (1110, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2136, (1 : Int)), (1112, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part14_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part14 = erdos1011LPSelectRows (coverPreRows 10 5 255 3 (erdos1011CapUniverse 10 5 7) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 7 255)) [248, 249, 250, 251, 252, 253, 256, 259, 260, 261, 262, 263, 264] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part14_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part14, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part14_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part15 : List Erdos1011Row := [⟨[(1400, (-1 : Int)), (1428, (-1 : Int)), (1430, (-1 : Int)), (1432, (-1 : Int)), (1460, (-1 : Int)), (1462, (-1 : Int)), (1464, (-1 : Int)), (1492, (-1 : Int)), (1494, (-1 : Int)), (1496, (-1 : Int)), (1524, (-1 : Int)), (1526, (-1 : Int)), (1528, (-1 : Int)), (1556, (-1 : Int)), (1558, (-1 : Int)), (1560, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1620, (-1 : Int)), (1622, (-1 : Int)), (1624, (-1 : Int)), (1656, (-1 : Int)), (1684, (-1 : Int)), (1686, (-1 : Int)), (1688, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1748, (-1 : Int)), (1750, (-1 : Int)), (1752, (-1 : Int)), (1780, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1812, (-1 : Int)), (1814, (-1 : Int)), (1816, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1876, (-1 : Int)), (1878, (-1 : Int)), (1880, (-1 : Int)), (1912, (-1 : Int)), (1940, (-1 : Int)), (1942, (-1 : Int)), (1944, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2004, (-1 : Int)), (2006, (-1 : Int)), (2008, (-1 : Int)), (2036, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2068, (-1 : Int)), (2070, (-1 : Int)), (2072, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2132, (-1 : Int)), (2134, (-1 : Int)), (2136, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int))], none, some (6 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part15_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part15, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part15,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part16 : List Erdos1011Row := [⟨[(1389, (-1 : Int)), (1414, (-1 : Int)), (1420, (-1 : Int)), (1421, (-1 : Int)), (1422, (-1 : Int)), (1430, (-1 : Int)), (1446, (-1 : Int)), (1452, (-1 : Int)), (1453, (-1 : Int)), (1454, (-1 : Int)), (1462, (-1 : Int)), (1478, (-1 : Int)), (1484, (-1 : Int)), (1485, (-1 : Int)), (1486, (-1 : Int)), (1494, (-1 : Int)), (1510, (-1 : Int)), (1516, (-1 : Int)), (1517, (-1 : Int)), (1518, (-1 : Int)), (1526, (-1 : Int)), (1542, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1558, (-1 : Int)), (1574, (-1 : Int)), (1580, (-1 : Int)), (1581, (-1 : Int)), (1582, (-1 : Int)), (1590, (-1 : Int)), (1606, (-1 : Int)), (1612, (-1 : Int)), (1613, (-1 : Int)), (1614, (-1 : Int)), (1622, (-1 : Int)), (1645, (-1 : Int)), (1670, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1686, (-1 : Int)), (1702, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1734, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1750, (-1 : Int)), (1766, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1782, (-1 : Int)), (1798, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1814, (-1 : Int)), (1830, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1846, (-1 : Int)), (1862, (-1 : Int)), (1868, (-1 : Int)), (1869, (-1 : Int)), (1870, (-1 : Int)), (1878, (-1 : Int)), (1901, (-1 : Int)), (1926, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1942, (-1 : Int)), (1958, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1974, (-1 : Int)), (1990, (-1 : Int)), (1996, (-1 : Int)), (1997, (-1 : Int)), (1998, (-1 : Int)), (2006, (-1 : Int)), (2022, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2038, (-1 : Int)), (2054, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2070, (-1 : Int)), (2086, (-1 : Int)), (2092, (-1 : Int)), (2093, (-1 : Int)), (2094, (-1 : Int)), (2102, (-1 : Int)), (2118, (-1 : Int)), (2124, (-1 : Int)), (2125, (-1 : Int)), (2126, (-1 : Int)), (2134, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int))], none, some (6 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part16_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part16, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part16,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 0, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part17 : List Erdos1011Row := [⟨[(1400, (-1 : Int)), (1413, (-1 : Int)), (1416, (-1 : Int)), (1417, (-1 : Int)), (1421, (-1 : Int)), (1432, (-1 : Int)), (1460, (-1 : Int)), (1462, (-1 : Int)), (1464, (-1 : Int)), (1476, (-1 : Int)), (1477, (-1 : Int)), (1478, (-1 : Int)), (1480, (-1 : Int)), (1481, (-1 : Int)), (1484, (-1 : Int)), (1485, (-1 : Int)), (1486, (-1 : Int)), (1492, (-1 : Int)), (1494, (-1 : Int)), (1496, (-1 : Int)), (1509, (-1 : Int)), (1512, (-1 : Int)), (1513, (-1 : Int)), (1517, (-1 : Int)), (1528, (-1 : Int)), (1541, (-1 : Int)), (1544, (-1 : Int)), (1545, (-1 : Int)), (1549, (-1 : Int)), (1560, (-1 : Int)), (1572, (-1 : Int)), (1573, (-1 : Int)), (1574, (-1 : Int)), (1576, (-1 : Int)), (1577, (-1 : Int)), (1580, (-1 : Int)), (1581, (-1 : Int)), (1582, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1604, (-1 : Int)), (1605, (-1 : Int)), (1606, (-1 : Int)), (1608, (-1 : Int)), (1609, (-1 : Int)), (1612, (-1 : Int)), (1613, (-1 : Int)), (1614, (-1 : Int)), (1620, (-1 : Int)), (1622, (-1 : Int)), (1624, (-1 : Int)), (1656, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1688, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1732, (-1 : Int)), (1733, (-1 : Int)), (1734, (-1 : Int)), (1736, (-1 : Int)), (1737, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1748, (-1 : Int)), (1750, (-1 : Int)), (1752, (-1 : Int)), (1765, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1784, (-1 : Int)), (1797, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1816, (-1 : Int)), (1828, (-1 : Int)), (1829, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1833, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1860, (-1 : Int)), (1861, (-1 : Int)), (1862, (-1 : Int)), (1864, (-1 : Int)), (1865, (-1 : Int)), (1868, (-1 : Int)), (1869, (-1 : Int)), (1870, (-1 : Int)), (1876, (-1 : Int)), (1878, (-1 : Int)), (1880, (-1 : Int)), (1912, (-1 : Int)), (1925, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (1944, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (1988, (-1 : Int)), (1989, (-1 : Int)), (1990, (-1 : Int)), (1992, (-1 : Int)), (1993, (-1 : Int)), (1996, (-1 : Int)), (1997, (-1 : Int)), (1998, (-1 : Int)), (2004, (-1 : Int)), (2006, (-1 : Int)), (2008, (-1 : Int)), (2021, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2040, (-1 : Int)), (2053, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2061, (-1 : Int)), (2072, (-1 : Int)), (2084, (-1 : Int)), (2085, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2089, (-1 : Int)), (2092, (-1 : Int)), (2093, (-1 : Int)), (2094, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2116, (-1 : Int)), (2117, (-1 : Int)), (2118, (-1 : Int)), (2120, (-1 : Int)), (2121, (-1 : Int)), (2124, (-1 : Int)), (2125, (-1 : Int)), (2126, (-1 : Int)), (2132, (-1 : Int)), (2134, (-1 : Int)), (2136, (-1 : Int)), (2, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (26, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (45, (-1 : Int)), (47, (-1 : Int)), (57, (-1 : Int)), (89, (-1 : Int)), (141, (1 : Int)), (182, (1 : Int)), (198, (1 : Int)), (204, (1 : Int)), (205, (1 : Int)), (206, (1 : Int)), (214, (1 : Int)), (237, (1 : Int)), (269, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (301, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (326, (1 : Int)), (332, (1 : Int)), (333, (1 : Int)), (334, (1 : Int)), (342, (1 : Int))], none, some (18 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part17_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part17, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part17,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 2, 0, 2, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part18 : List Erdos1011Row := [⟨[(1390, (-1 : Int)), (1422, (-1 : Int)), (1454, (-1 : Int)), (1486, (-1 : Int)), (1518, (-1 : Int)), (1550, (-1 : Int)), (1582, (-1 : Int)), (1614, (-1 : Int)), (1646, (-1 : Int)), (1678, (-1 : Int)), (1710, (-1 : Int)), (1742, (-1 : Int)), (1774, (-1 : Int)), (1806, (-1 : Int)), (1838, (-1 : Int)), (1870, (-1 : Int)), (1902, (-1 : Int)), (1934, (-1 : Int)), (1966, (-1 : Int)), (1998, (-1 : Int)), (2030, (-1 : Int)), (2062, (-1 : Int)), (2094, (-1 : Int)), (2126, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (14, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int)), (238, (1 : Int)), (270, (1 : Int)), (302, (1 : Int)), (334, (1 : Int))], none, some (6 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part18_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part18, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part18,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 0, 0, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part19 : List Erdos1011Row := [⟨[(1389, (-1 : Int)), (1420, (-1 : Int)), (1421, (-1 : Int)), (1422, (-1 : Int)), (1452, (-1 : Int)), (1453, (-1 : Int)), (1454, (-1 : Int)), (1484, (-1 : Int)), (1485, (-1 : Int)), (1486, (-1 : Int)), (1516, (-1 : Int)), (1517, (-1 : Int)), (1518, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1580, (-1 : Int)), (1581, (-1 : Int)), (1582, (-1 : Int)), (1612, (-1 : Int)), (1613, (-1 : Int)), (1614, (-1 : Int)), (1645, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1868, (-1 : Int)), (1869, (-1 : Int)), (1870, (-1 : Int)), (1901, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1996, (-1 : Int)), (1997, (-1 : Int)), (1998, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2092, (-1 : Int)), (2093, (-1 : Int)), (2094, (-1 : Int)), (2124, (-1 : Int)), (2125, (-1 : Int)), (2126, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int)), (89, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int)), (238, (1 : Int)), (270, (1 : Int)), (302, (1 : Int)), (334, (1 : Int))], none, some (6 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part19_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part19, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part19,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 0, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part20 : List Erdos1011Row := [⟨[(1398, (-1 : Int)), (1430, (-1 : Int)), (1462, (-1 : Int)), (1494, (-1 : Int)), (1526, (-1 : Int)), (1558, (-1 : Int)), (1590, (-1 : Int)), (1622, (-1 : Int)), (1654, (-1 : Int)), (1686, (-1 : Int)), (1718, (-1 : Int)), (1750, (-1 : Int)), (1782, (-1 : Int)), (1814, (-1 : Int)), (1846, (-1 : Int)), (1878, (-1 : Int)), (1910, (-1 : Int)), (1942, (-1 : Int)), (1974, (-1 : Int)), (2006, (-1 : Int)), (2038, (-1 : Int)), (2070, (-1 : Int)), (2102, (-1 : Int)), (2134, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (24, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int))], none, some (6 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part20_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part20, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part20,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 0, 0, 0, 0, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part21 : List Erdos1011Row := [⟨[(1398, (-1 : Int)), (1430, (-1 : Int)), (1462, (-1 : Int)), (1494, (-1 : Int)), (1510, (-1 : Int)), (1516, (-1 : Int)), (1517, (-1 : Int)), (1518, (-1 : Int)), (1526, (-1 : Int)), (1542, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1558, (-1 : Int)), (1574, (-1 : Int)), (1580, (-1 : Int)), (1581, (-1 : Int)), (1582, (-1 : Int)), (1590, (-1 : Int)), (1606, (-1 : Int)), (1612, (-1 : Int)), (1613, (-1 : Int)), (1614, (-1 : Int)), (1622, (-1 : Int)), (1654, (-1 : Int)), (1686, (-1 : Int)), (1718, (-1 : Int)), (1750, (-1 : Int)), (1766, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1782, (-1 : Int)), (1798, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1814, (-1 : Int)), (1830, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1846, (-1 : Int)), (1862, (-1 : Int)), (1868, (-1 : Int)), (1869, (-1 : Int)), (1870, (-1 : Int)), (1878, (-1 : Int)), (1910, (-1 : Int)), (1942, (-1 : Int)), (1974, (-1 : Int)), (2006, (-1 : Int)), (2022, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2038, (-1 : Int)), (2054, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2070, (-1 : Int)), (2086, (-1 : Int)), (2092, (-1 : Int)), (2093, (-1 : Int)), (2094, (-1 : Int)), (2102, (-1 : Int)), (2118, (-1 : Int)), (2124, (-1 : Int)), (2125, (-1 : Int)), (2126, (-1 : Int)), (2134, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (47, (-1 : Int)), (56, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (237, (1 : Int)), (262, (1 : Int)), (268, (1 : Int)), (269, (1 : Int)), (270, (1 : Int)), (278, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (301, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (326, (1 : Int)), (332, (1 : Int)), (333, (1 : Int)), (334, (1 : Int)), (342, (1 : Int))], none, some (18 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part21_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part21, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part21,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 0, 0, 2, 0, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part22 : List Erdos1011Row := [⟨[(1385, (-1 : Int)), (1413, (-1 : Int)), (1417, (-1 : Int)), (1421, (-1 : Int)), (1448, (-1 : Int)), (1449, (-1 : Int)), (1460, (-1 : Int)), (1462, (-1 : Int)), (1464, (-1 : Int)), (1476, (-1 : Int)), (1477, (-1 : Int)), (1478, (-1 : Int)), (1480, (-1 : Int)), (1481, (-1 : Int)), (1484, (-1 : Int)), (1485, (-1 : Int)), (1486, (-1 : Int)), (1492, (-1 : Int)), (1494, (-1 : Int)), (1496, (-1 : Int)), (1509, (-1 : Int)), (1513, (-1 : Int)), (1517, (-1 : Int)), (1541, (-1 : Int)), (1545, (-1 : Int)), (1549, (-1 : Int)), (1572, (-1 : Int)), (1573, (-1 : Int)), (1574, (-1 : Int)), (1576, (-1 : Int)), (1577, (-1 : Int)), (1580, (-1 : Int)), (1581, (-1 : Int)), (1582, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1604, (-1 : Int)), (1605, (-1 : Int)), (1606, (-1 : Int)), (1608, (-1 : Int)), (1609, (-1 : Int)), (1612, (-1 : Int)), (1613, (-1 : Int)), (1614, (-1 : Int)), (1620, (-1 : Int)), (1622, (-1 : Int)), (1624, (-1 : Int)), (1641, (-1 : Int)), (1669, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1704, (-1 : Int)), (1705, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1732, (-1 : Int)), (1733, (-1 : Int)), (1734, (-1 : Int)), (1736, (-1 : Int)), (1737, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1748, (-1 : Int)), (1750, (-1 : Int)), (1752, (-1 : Int)), (1765, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1797, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1828, (-1 : Int)), (1829, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1833, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1860, (-1 : Int)), (1861, (-1 : Int)), (1862, (-1 : Int)), (1864, (-1 : Int)), (1865, (-1 : Int)), (1868, (-1 : Int)), (1869, (-1 : Int)), (1870, (-1 : Int)), (1876, (-1 : Int)), (1878, (-1 : Int)), (1880, (-1 : Int)), (1897, (-1 : Int)), (1925, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (1960, (-1 : Int)), (1961, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (1988, (-1 : Int)), (1989, (-1 : Int)), (1990, (-1 : Int)), (1992, (-1 : Int)), (1993, (-1 : Int)), (1996, (-1 : Int)), (1997, (-1 : Int)), (1998, (-1 : Int)), (2004, (-1 : Int)), (2006, (-1 : Int)), (2008, (-1 : Int)), (2021, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2053, (-1 : Int)), (2057, (-1 : Int)), (2061, (-1 : Int)), (2084, (-1 : Int)), (2085, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2089, (-1 : Int)), (2092, (-1 : Int)), (2093, (-1 : Int)), (2094, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2116, (-1 : Int)), (2117, (-1 : Int)), (2118, (-1 : Int)), (2120, (-1 : Int)), (2121, (-1 : Int)), (2124, (-1 : Int)), (2125, (-1 : Int)), (2126, (-1 : Int)), (2132, (-1 : Int)), (2134, (-1 : Int)), (2136, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (25, (-1 : Int)), (27, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (45, (-1 : Int)), (47, (-1 : Int)), (57, (-1 : Int)), (89, (-1 : Int)), (141, (1 : Int)), (182, (1 : Int)), (198, (1 : Int)), (204, (1 : Int)), (205, (1 : Int)), (206, (1 : Int)), (214, (1 : Int)), (237, (1 : Int)), (269, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (301, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (326, (1 : Int)), (332, (1 : Int)), (333, (1 : Int)), (334, (1 : Int)), (342, (1 : Int))], none, some (18 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part22_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part22, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part22,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 2, 0, 2, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3 : List Erdos1011Row := (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part0 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part1 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part2 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part3 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part4 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part5 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part6 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part7 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part8 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part9 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part10 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part11 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part12 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part13 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part14 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part15 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part16 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part17 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part18 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part19 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part20 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part21 ++ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part22))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_subset : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part0 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part1 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part2 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part3 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part4 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part5 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part6 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part7 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part8 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part9 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part10 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part11 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part12 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part13 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part14 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part15 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part16 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part17 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part18 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part19 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part20 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part21 ++ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part22)))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part21_sub r h
  exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_part22_sub r hr
#print axioms erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse3_subset
end ProofLab.Erdos1011N41
