import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(27, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(38, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(25, (1 : Int)), (137, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part0_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part0 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [0, 1, 18, 36, 64, 67, 68, 82, 88, 94, 97, 100, 107, 116, 120, 152, 156, 161, 162, 177, 183, 199, 201, 202] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part0, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part1 : List Erdos1011Row := [⟨[(26, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (245, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part1_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part1 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [203, 214, 231, 235, 245, 251, 255, 256, 259, 263, 264, 273, 310, 311, 336, 339, 346, 351, 368, 369, 372, 376, 381, 385] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part1, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part2 : List Erdos1011Row := [⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (629, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part2_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part2 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [387, 392, 405, 407, 425, 426, 427, 431, 432, 433, 435, 443, 444, 445, 446, 452, 465, 467, 470, 474, 476, 484, 494, 496] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part2, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part3 : List Erdos1011Row := [⟨[(69, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part3_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part3 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [497, 499, 500, 503, 508, 510, 511, 516, 519, 526, 530, 532, 534, 539, 540, 549, 563, 568, 569, 577, 582, 590, 591, 601] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part3, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part4 : List Erdos1011Row := [⟨[(7, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(142, (1 : Int)), (185, (2 : Int)), (262, (1 : Int)), (390, (1 : Int)), (622, (1 : Int)), (633, (2 : Int)), (649, (2 : Int)), (652, (1 : Int)), (654, (3 : Int)), (681, (2 : Int)), (693, (2 : Int)), (694, (2 : Int)), (696, (2 : Int)), (697, (4 : Int)), (742, (1 : Int)), (772, (1 : Int)), (774, (3 : Int)), (870, (1 : Int)), (900, (1 : Int)), (902, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(185, (2 : Int)), (633, (2 : Int)), (649, (2 : Int)), (654, (2 : Int)), (681, (2 : Int)), (693, (2 : Int)), (694, (2 : Int)), (696, (2 : Int)), (697, (4 : Int)), (774, (2 : Int)), (902, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part4_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part4 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [604, 610, 611, 613, 614, 615, 618, 626, 627, 642, 668, 703, 704, 707, 708, 709, 710, 711, 712, 757, 768, 914, 935, 1035] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part4, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part5 : List Erdos1011Row := [⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part5_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part5 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [1036, 1038, 1040] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part5, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part6 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (6, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (37, (-1 : Int)), (46, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int)), (141, (1 : Int)), (174, (1 : Int)), (246, (1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (428, (1 : Int)), (430, (1 : Int)), (621, (1 : Int)), (653, (1 : Int)), (684, (1 : Int)), (685, (1 : Int)), (686, (1 : Int)), (741, (1 : Int)), (744, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (756, (1 : Int)), (757, (1 : Int)), (758, (1 : Int)), (760, (1 : Int)), (761, (1 : Int)), (773, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (940, (1 : Int)), (942, (1 : Int))], none, some (28 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part6, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part6,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 2, 0, 1, 0, 2, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part7 : List Erdos1011Row := [⟨[(13, (-1 : Int)), (15, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (48, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (68, (-1 : Int)), (79, (-1 : Int)), (137, (1 : Int)), (173, (1 : Int)), (233, (1 : Int)), (245, (1 : Int)), (249, (1 : Int)), (265, (1 : Int)), (617, (1 : Int)), (629, (1 : Int)), (633, (1 : Int)), (649, (1 : Int)), (677, (1 : Int)), (681, (1 : Int)), (685, (1 : Int)), (693, (1 : Int)), (697, (1 : Int)), (745, (1 : Int)), (757, (1 : Int)), (761, (1 : Int)), (777, (1 : Int))], none, some (18 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part7, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part7,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 2, 1, 2, 1, 2, 1, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse5 : List Erdos1011Row := (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part0 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part1 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part2 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part3 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part4 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part5 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part6 ++ erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part7)))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_subset : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse5, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part0 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part1 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part2 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part3 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part4 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part5 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part6 ++ erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part7))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part6_sub r h
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_part7_sub r hr
#print axioms erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_subset
end ProofLab.Erdos1011N41
