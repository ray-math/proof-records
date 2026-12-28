import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(4, (1 : Int)), (8, (1 : Int)), (48, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(5, (1 : Int)), (7, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(5, (1 : Int)), (8, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(7, (1 : Int)), (8, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(14, (1 : Int)), (16, (1 : Int)), (46, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (36, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(38, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int)), (47, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(46, (1 : Int)), (48, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(47, (1 : Int)), (48, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(56, (1 : Int)), (58, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(57, (1 : Int)), (58, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(67, (1 : Int)), (68, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part0_eq : erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 101 2) [0, 8, 15, 24, 27, 28, 33, 36, 49, 50, 64, 66, 67, 68, 85, 86, 87, 88, 104, 105, 107, 111, 113, 116] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part1 : List Erdos1011Row := [⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (16 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (293, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part1_eq : erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 101 2) [150, 180, 191, 211, 222, 245, 246, 248, 254, 274, 294, 315, 320, 336, 342, 357, 358, 361, 371, 377, 393, 399, 414, 417] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part2 : List Erdos1011Row := [⟨[(67, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part2_eq : erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 101 2) [429, 437, 464, 474, 500, 503, 523, 533, 553, 559, 575, 581, 597, 599, 600, 610, 617, 629, 638, 654, 657, 668, 678, 704] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part3 : List Erdos1011Row := [⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part3_eq : erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 101 2) [713, 740, 743, 761, 780, 815, 826, 848, 864, 890, 894, 911, 921, 947, 958, 983, 988, 1004, 1006, 1018, 1068, 1072, 1075, 1084] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part4 : List Erdos1011Row := [⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part4_eq : erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 101 2) [1088, 1089, 1090, 1092, 1094, 1095, 1096, 1102, 1120, 1127, 1146, 1177, 1184, 1203, 1222, 1224, 1225, 1227, 1228, 1232, 1236, 1247, 1250, 1259] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part5 : List Erdos1011Row := [⟨[(14, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(756, (1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part5_eq : erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 101 2) [1288, 1290, 1312, 1316, 1317, 1318, 1325, 1335, 1348, 1353, 1361, 1374, 1394, 1410, 1435, 1440, 1452, 1468, 1493, 1504, 1529, 1534, 1549, 1551] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part6 : List Erdos1011Row := [⟨[(67, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(884, (1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part6_eq : erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 101 2) [1569, 1613, 1619, 1623, 1624, 1625, 1634, 1642, 1655, 1660, 1668, 1679, 1701, 1717, 1742, 1747, 1762, 1775, 1800, 1811, 1834, 1841, 1858, 1874] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part7 : List Erdos1011Row := [⟨[(58, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(201, (2 : Int)), (622, (2 : Int)), (630, (2 : Int)), (649, (2 : Int)), (681, (2 : Int)), (709, (2 : Int)), (710, (2 : Int)), (712, (2 : Int)), (713, (4 : Int)), (742, (2 : Int)), (870, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-24 : Int)⟩,
    ⟨[(622, (2 : Int)), (630, (2 : Int)), (713, (2 : Int)), (742, (2 : Int)), (870, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-30 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part7_eq : erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 101 2) [1918, 1920, 1929, 1951, 1967, 1990, 1996, 2009, 2030, 2073, 2091, 2135, 2242, 2244, 2384, 2385, 2386, 2387, 2388, 2389] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part8 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (29, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (56, (-1 : Int)), (59, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (248, (1 : Int)), (276, (1 : Int)), (278, (1 : Int)), (280, (1 : Int)), (308, (1 : Int)), (310, (1 : Int)), (312, (1 : Int)), (340, (1 : Int)), (342, (1 : Int)), (344, (1 : Int)), (376, (1 : Int)), (404, (1 : Int)), (406, (1 : Int)), (408, (1 : Int)), (436, (1 : Int)), (438, (1 : Int)), (440, (1 : Int)), (468, (1 : Int)), (470, (1 : Int)), (472, (1 : Int)), (504, (1 : Int)), (532, (1 : Int)), (534, (1 : Int)), (536, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (596, (1 : Int)), (630, (1 : Int)), (662, (1 : Int)), (694, (1 : Int)), (726, (1 : Int)), (756, (1 : Int)), (758, (1 : Int)), (760, (1 : Int)), (788, (1 : Int)), (790, (1 : Int)), (792, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (852, (1 : Int)), (884, (1 : Int)), (886, (1 : Int)), (888, (1 : Int)), (916, (1 : Int)), (918, (1 : Int)), (920, (1 : Int)), (948, (1 : Int)), (950, (1 : Int)), (952, (1 : Int)), (980, (1 : Int)), (1012, (1 : Int)), (1014, (1 : Int)), (1016, (1 : Int)), (1044, (1 : Int)), (1076, (1 : Int))], none, some (59 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part8, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part8,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 1, 1, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part9 : List Erdos1011Row := [⟨[(13, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (24, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (29, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (59, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (141, (1 : Int)), (173, (1 : Int)), (205, (1 : Int)), (233, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (293, (1 : Int)), (297, (1 : Int)), (301, (1 : Int)), (325, (1 : Int)), (329, (1 : Int)), (333, (1 : Int)), (361, (1 : Int)), (389, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (421, (1 : Int)), (425, (1 : Int)), (429, (1 : Int)), (453, (1 : Int)), (457, (1 : Int)), (461, (1 : Int)), (489, (1 : Int)), (517, (1 : Int)), (521, (1 : Int)), (525, (1 : Int)), (549, (1 : Int)), (553, (1 : Int)), (557, (1 : Int)), (581, (1 : Int)), (621, (1 : Int)), (653, (1 : Int)), (685, (1 : Int)), (717, (1 : Int)), (741, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (773, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (805, (1 : Int)), (809, (1 : Int)), (813, (1 : Int)), (837, (1 : Int)), (869, (1 : Int)), (873, (1 : Int)), (877, (1 : Int)), (901, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (933, (1 : Int)), (937, (1 : Int)), (941, (1 : Int)), (965, (1 : Int)), (997, (1 : Int)), (1001, (1 : Int)), (1005, (1 : Int)), (1029, (1 : Int)), (1061, (1 : Int))], none, some (59 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part9, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part9,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 2, 1, 2, 2, 2, 1, 1, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse3 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part0 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part1 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part2 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part3 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part4 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part5 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part6 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part7 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part8 ++ erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part9)))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse3, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part0 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part1 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part2 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part3 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part4 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part5 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part6 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part7 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part8 ++ erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part9))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part8_sub r h
  exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_part9_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_subset
end ProofLab.Erdos1011N41
