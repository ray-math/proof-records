import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(9, (1 : Int)), (19, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(3, (1 : Int)), (9, (1 : Int)), (39, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(6, (1 : Int)), (7, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(19, (1 : Int)), (29, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (35, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(29, (1 : Int)), (39, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(45, (1 : Int)), (47, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(46, (1 : Int)), (47, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(56, (1 : Int)), (57, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (16 : Int)⟩,
    ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part0_eq : erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 5) [0, 1, 5, 7, 18, 20, 30, 36, 40, 42, 64, 65, 67, 69, 85, 86, 87, 101, 104, 110, 150, 186, 217, 243] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part1 : List Erdos1011Row := [⟨[(5, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part1_eq : erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 5) [244, 245, 264, 314, 325, 354, 357, 365, 369, 382, 411, 415, 422, 426, 447, 493, 498, 509, 520, 538, 543, 544, 548, 550] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part2 : List Erdos1011Row := [⟨[(8, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (485, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part2_eq : erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 5) [572, 574, 577, 581, 591, 631, 634, 638, 648, 676, 679, 681, 682, 690, 693, 698, 703, 704, 707, 713, 729, 766, 770, 772] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part3 : List Erdos1011Row := [⟨[(27, (1 : Int)), (488, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part3_eq : erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 5) [774, 779, 789, 817, 821, 826, 835, 842, 848, 860, 864, 882, 889, 900, 909, 915, 920, 929, 934, 942, 954, 958, 976, 981] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part4 : List Erdos1011Row := [⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(646, (1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part4_eq : erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 5) [1071, 1075, 1076, 1085, 1090, 1096, 1102, 1107, 1118, 1120, 1123, 1129, 1137, 1175, 1177, 1180, 1186, 1194, 1222, 1227, 1236, 1238, 1239, 1244] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part5 : List Erdos1011Row := [⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part5_eq : erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 5) [1247, 1252, 1262, 1275, 1313, 1318, 1320, 1326, 1337, 1361, 1367, 1373, 1381, 1388, 1395, 1406, 1413, 1428, 1433, 1444, 1455, 1461, 1467, 1475] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part6 : List Erdos1011Row := [⟨[(67, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part6_eq : erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 5) [1482, 1489, 1500, 1507, 1522, 1529, 1538, 1551, 1556, 1565, 1578, 1591, 1602, 1611, 1633, 1635, 1638, 1640, 1644, 1650, 1652, 1653, 1654, 1657] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part7 : List Erdos1011Row := [⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part7_eq : erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 5) [1660, 1663, 1680, 1685, 1693, 1694, 1702, 1705, 1710, 1720, 1732, 1774, 1779, 1783, 1788, 1790, 1796, 1799, 1804, 1814, 1826, 1864, 1865, 1866] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part8 : List Erdos1011Row := [⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part8_eq : erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part8 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 5) [1872, 1880, 1881, 1888, 1894, 1896, 1897, 1902, 1903, 1924, 1930, 1935, 1936, 1937, 1938, 1939, 1940, 1942, 1952, 1970, 2008, 2018, 2028, 2040] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part8, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part9 : List Erdos1011Row := [⟨[(27, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(201, (2 : Int)), (366, (1 : Int)), (374, (1 : Int)), (393, (2 : Int)), (425, (2 : Int)), (453, (2 : Int)), (454, (2 : Int)), (456, (2 : Int)), (457, (4 : Int)), (486, (1 : Int)), (622, (1 : Int)), (630, (1 : Int)), (649, (2 : Int)), (681, (2 : Int)), (709, (2 : Int)), (710, (2 : Int)), (712, (2 : Int)), (713, (4 : Int)), (742, (1 : Int)), (873, (2 : Int)), (876, (1 : Int)), (878, (3 : Int)), (884, (1 : Int)), (886, (3 : Int)), (901, (2 : Int)), (902, (2 : Int)), (904, (2 : Int)), (905, (4 : Int)), (933, (2 : Int)), (934, (2 : Int)), (936, (2 : Int)), (937, (4 : Int)), (964, (2 : Int)), (965, (4 : Int)), (966, (4 : Int)), (968, (4 : Int)), (996, (1 : Int)), (998, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (26 : Int)⟩,
    ⟨[(201, (1 : Int)), (366, (1 : Int)), (374, (1 : Int)), (393, (1 : Int)), (425, (1 : Int)), (453, (1 : Int)), (454, (1 : Int)), (456, (1 : Int)), (457, (3 : Int)), (486, (1 : Int)), (622, (1 : Int)), (630, (1 : Int)), (649, (1 : Int)), (681, (1 : Int)), (709, (1 : Int)), (710, (1 : Int)), (712, (1 : Int)), (713, (3 : Int)), (742, (1 : Int)), (873, (1 : Int)), (876, (1 : Int)), (878, (3 : Int)), (884, (1 : Int)), (886, (3 : Int)), (901, (1 : Int)), (902, (1 : Int)), (904, (1 : Int)), (905, (3 : Int)), (933, (1 : Int)), (934, (1 : Int)), (936, (1 : Int)), (937, (3 : Int)), (964, (1 : Int)), (965, (3 : Int)), (966, (3 : Int)), (968, (3 : Int)), (996, (1 : Int)), (998, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (4 : Int)⟩,
    ⟨[(366, (1 : Int)), (374, (1 : Int)), (457, (2 : Int)), (486, (1 : Int)), (622, (1 : Int)), (630, (1 : Int)), (713, (2 : Int)), (742, (1 : Int)), (876, (1 : Int)), (878, (3 : Int)), (884, (1 : Int)), (886, (3 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (966, (2 : Int)), (968, (2 : Int)), (996, (1 : Int)), (998, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-18 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part9_eq : erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part9 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 5) [2048, 2051, 2062, 2070, 2080, 2090, 2102, 2110, 2124, 2132, 2135, 2143, 2263, 2264, 2265, 2384, 2385, 2386, 2387, 2388, 2389] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part9, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part10 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (37, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (89, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int)), (248, (1 : Int)), (262, (1 : Int)), (270, (1 : Int)), (276, (1 : Int)), (278, (1 : Int)), (280, (1 : Int)), (294, (1 : Int)), (302, (1 : Int)), (308, (1 : Int)), (310, (1 : Int)), (312, (1 : Int)), (326, (1 : Int)), (334, (1 : Int)), (340, (1 : Int)), (342, (1 : Int)), (344, (1 : Int)), (365, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (428, (1 : Int)), (429, (1 : Int)), (430, (1 : Int)), (460, (1 : Int)), (461, (1 : Int)), (462, (1 : Int)), (485, (1 : Int)), (488, (1 : Int)), (489, (1 : Int)), (493, (1 : Int)), (504, (1 : Int)), (516, (1 : Int)), (517, (1 : Int)), (518, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (532, (1 : Int)), (534, (1 : Int)), (536, (1 : Int)), (548, (1 : Int)), (549, (1 : Int)), (550, (1 : Int)), (552, (1 : Int)), (553, (1 : Int)), (556, (1 : Int)), (557, (1 : Int)), (558, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (580, (1 : Int)), (581, (1 : Int)), (582, (1 : Int)), (584, (1 : Int)), (588, (1 : Int)), (596, (1 : Int)), (621, (1 : Int)), (652, (1 : Int)), (653, (1 : Int)), (654, (1 : Int)), (684, (1 : Int)), (685, (1 : Int)), (686, (1 : Int)), (716, (1 : Int)), (717, (1 : Int)), (718, (1 : Int)), (741, (1 : Int)), (744, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (760, (1 : Int)), (772, (1 : Int)), (773, (1 : Int)), (774, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (788, (1 : Int)), (790, (1 : Int)), (792, (1 : Int)), (804, (1 : Int)), (805, (1 : Int)), (806, (1 : Int)), (808, (1 : Int)), (809, (1 : Int)), (812, (1 : Int)), (813, (1 : Int)), (814, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (836, (1 : Int)), (837, (1 : Int)), (838, (1 : Int)), (840, (1 : Int)), (844, (1 : Int)), (852, (1 : Int)), (877, (1 : Int)), (908, (1 : Int)), (909, (1 : Int)), (910, (1 : Int)), (940, (1 : Int)), (941, (1 : Int)), (942, (1 : Int)), (972, (1 : Int)), (997, (1 : Int)), (1000, (1 : Int)), (1001, (1 : Int)), (1005, (1 : Int)), (1016, (1 : Int)), (1028, (1 : Int)), (1029, (1 : Int)), (1030, (1 : Int)), (1032, (1 : Int)), (1036, (1 : Int)), (1044, (1 : Int)), (1060, (1 : Int)), (1061, (1 : Int)), (1062, (1 : Int)), (1064, (1 : Int)), (1068, (1 : Int)), (1076, (1 : Int)), (1092, (1 : Int))], none, some (130 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part10, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part10,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 2, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l5_R253J101t5_sparse7 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part0 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part1 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part2 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part3 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part4 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part5 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part6 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part7 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part8 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part9 ++ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part10))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part0 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part1 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part2 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part3 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part4 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part5 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part6 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part7 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part8 ++ (erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part9 ++ erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part10)))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part9_sub r h
  exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_part10_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t5_sparse7_subset
end ProofLab.Erdos1011N41
