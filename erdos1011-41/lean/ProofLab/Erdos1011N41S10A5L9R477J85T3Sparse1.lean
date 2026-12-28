import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(27, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (58, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(47, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(5, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part0_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part0 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [0, 5, 15, 18, 36, 38, 41, 58, 64, 68, 82, 85, 94, 100, 102, 107, 110, 116, 120, 157, 161, 177, 191, 199] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part0, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part1 : List Erdos1011Row := [⟨[(6, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(424, (1 : Int)), (26, (-1 : Int)), (28, (-1 : Int)), (68, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(436, (1 : Int)), (46, (-1 : Int)), (48, (-1 : Int)), (68, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part1_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part1 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [201, 203, 219, 220, 233, 254, 255, 274, 302, 306, 310, 311, 315, 334, 339, 349, 358, 363, 368, 369, 373, 386, 387, 395] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part1, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part2 : List Erdos1011Row := [⟨[(9, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part2_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part2 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [405, 408, 412, 420, 425, 426, 427, 432, 433, 436, 443, 444, 445, 446, 455, 465, 468, 474, 482, 494, 496, 499, 500, 503] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part2, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part3 : List Erdos1011Row := [⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part3_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part3 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [508, 510, 511, 516, 521, 522, 531, 532, 549, 574, 601, 603, 610, 612, 613, 614, 615, 617, 628, 643, 666, 668, 670, 685] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part3, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part4 : List Erdos1011Row := [⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(142, (1 : Int)), (185, (2 : Int)), (262, (1 : Int)), (390, (1 : Int)), (622, (1 : Int)), (633, (2 : Int)), (649, (2 : Int)), (652, (1 : Int)), (654, (3 : Int)), (681, (2 : Int)), (693, (2 : Int)), (694, (2 : Int)), (696, (2 : Int)), (697, (4 : Int)), (742, (1 : Int)), (772, (1 : Int)), (774, (3 : Int)), (870, (1 : Int)), (900, (1 : Int)), (902, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(142, (1 : Int)), (262, (1 : Int)), (390, (1 : Int)), (622, (1 : Int)), (652, (1 : Int)), (654, (3 : Int)), (697, (2 : Int)), (742, (1 : Int)), (772, (1 : Int)), (774, (3 : Int)), (870, (1 : Int)), (900, (1 : Int)), (902, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-18 : Int)⟩,
    ⟨[(185, (2 : Int)), (633, (2 : Int)), (649, (2 : Int)), (654, (2 : Int)), (681, (2 : Int)), (693, (2 : Int)), (694, (2 : Int)), (696, (2 : Int)), (697, (4 : Int)), (774, (2 : Int)), (902, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part4_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part4 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [692, 697, 703, 704, 708, 709, 710, 711, 712, 715, 743, 751, 765, 776, 787, 795, 914, 916, 935, 1035, 1036, 1038, 1040] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part4, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part5 : List Erdos1011Row := [⟨[(1126, (1 : Int)), (1134, (1 : Int)), (1142, (1 : Int)), (1156, (1 : Int)), (1157, (1 : Int)), (1158, (1 : Int)), (1160, (1 : Int)), (1161, (1 : Int)), (1164, (1 : Int)), (1165, (1 : Int)), (1166, (1 : Int)), (1190, (1 : Int)), (1198, (1 : Int)), (1206, (1 : Int)), (1254, (1 : Int)), (1262, (1 : Int)), (1270, (1 : Int)), (1284, (1 : Int)), (1285, (1 : Int)), (1286, (1 : Int)), (1288, (1 : Int)), (1289, (1 : Int)), (1292, (1 : Int)), (1293, (1 : Int)), (1294, (1 : Int)), (1382, (1 : Int)), (1390, (1 : Int)), (1398, (1 : Int)), (1412, (1 : Int)), (1414, (1 : Int)), (1416, (1 : Int)), (1420, (1 : Int)), (1422, (1 : Int)), (1446, (1 : Int)), (1454, (1 : Int)), (1462, (1 : Int)), (1636, (1 : Int)), (1637, (1 : Int)), (1638, (1 : Int)), (1640, (1 : Int)), (1641, (1 : Int)), (1644, (1 : Int)), (1645, (1 : Int)), (1646, (1 : Int)), (1652, (1 : Int)), (1653, (1 : Int)), (1654, (1 : Int)), (1656, (1 : Int)), (1657, (1 : Int)), (1668, (1 : Int)), (1669, (1 : Int)), (1670, (1 : Int)), (1672, (1 : Int)), (1673, (1 : Int)), (1676, (1 : Int)), (1677, (1 : Int)), (1678, (1 : Int)), (1700, (1 : Int)), (1701, (1 : Int)), (1702, (1 : Int)), (1704, (1 : Int)), (1705, (1 : Int)), (1708, (1 : Int)), (1709, (1 : Int)), (1710, (1 : Int)), (1716, (1 : Int)), (1717, (1 : Int)), (1718, (1 : Int)), (1720, (1 : Int)), (1721, (1 : Int)), (1764, (1 : Int)), (1765, (1 : Int)), (1766, (1 : Int)), (1768, (1 : Int)), (1769, (1 : Int)), (1772, (1 : Int)), (1773, (1 : Int)), (1774, (1 : Int)), (1780, (1 : Int)), (1781, (1 : Int)), (1782, (1 : Int)), (1784, (1 : Int)), (1785, (1 : Int)), (1796, (1 : Int)), (1797, (1 : Int)), (1798, (1 : Int)), (1800, (1 : Int)), (1801, (1 : Int)), (1804, (1 : Int)), (1805, (1 : Int)), (1806, (1 : Int)), (1892, (1 : Int)), (1894, (1 : Int)), (1896, (1 : Int)), (1900, (1 : Int)), (1902, (1 : Int)), (1908, (1 : Int)), (1910, (1 : Int)), (1912, (1 : Int)), (1924, (1 : Int)), (1926, (1 : Int)), (1928, (1 : Int)), (1932, (1 : Int)), (1934, (1 : Int)), (1956, (1 : Int)), (1958, (1 : Int)), (1960, (1 : Int)), (1964, (1 : Int)), (1966, (1 : Int)), (1972, (1 : Int)), (1974, (1 : Int)), (1976, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(1165, (1 : Int)), (141, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1206, (1 : Int)), (182, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1270, (1 : Int)), (246, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1293, (1 : Int)), (269, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1398, (1 : Int)), (374, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1416, (1 : Int)), (392, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1462, (1 : Int)), (438, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1654, (1 : Int)), (630, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1669, (1 : Int)), (645, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1672, (1 : Int)), (648, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1673, (1 : Int)), (649, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1702, (1 : Int)), (678, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1709, (1 : Int)), (685, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1797, (1 : Int)), (773, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1800, (1 : Int)), (776, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1801, (1 : Int)), (777, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1896, (1 : Int)), (872, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part5_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part5 = erdos1011LPSelectRows (coverPreRows 10 9 477 3 (erdos1011CapUniverse 10 9 5) (erdos1011CandPairs 10 9) (erdos1011CoverCandidates 10 9 5 477)) [0, 10, 14, 17, 24, 28, 31, 36, 47, 51, 53, 54, 56, 60, 64, 65, 68, 77, 81, 85, 87, 88, 90, 94] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part5, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part5_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part6 : List Erdos1011Row := [⟨[(1908, (1 : Int)), (884, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1910, (1 : Int)), (886, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1912, (1 : Int)), (888, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1126, (-1 : Int)), (1134, (-1 : Int)), (1142, (-1 : Int)), (1158, (-1 : Int)), (1166, (-1 : Int)), (1190, (-1 : Int)), (1198, (-1 : Int)), (1206, (-1 : Int)), (1254, (-1 : Int)), (1262, (-1 : Int)), (1270, (-1 : Int)), (1286, (-1 : Int)), (1294, (-1 : Int)), (1382, (-1 : Int)), (1390, (-1 : Int)), (1398, (-1 : Int)), (1414, (-1 : Int)), (1422, (-1 : Int)), (1446, (-1 : Int)), (1454, (-1 : Int)), (1462, (-1 : Int)), (1638, (-1 : Int)), (1646, (-1 : Int)), (1654, (-1 : Int)), (1670, (-1 : Int)), (1678, (-1 : Int)), (1702, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1766, (-1 : Int)), (1774, (-1 : Int)), (1782, (-1 : Int)), (1798, (-1 : Int)), (1806, (-1 : Int)), (1894, (-1 : Int)), (1902, (-1 : Int)), (1910, (-1 : Int)), (1926, (-1 : Int)), (1934, (-1 : Int)), (1958, (-1 : Int)), (1966, (-1 : Int)), (1974, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(1156, (-1 : Int)), (1157, (-1 : Int)), (1158, (-1 : Int)), (1160, (-1 : Int)), (1161, (-1 : Int)), (1164, (-1 : Int)), (1165, (-1 : Int)), (1166, (-1 : Int)), (1284, (-1 : Int)), (1285, (-1 : Int)), (1286, (-1 : Int)), (1288, (-1 : Int)), (1289, (-1 : Int)), (1292, (-1 : Int)), (1293, (-1 : Int)), (1294, (-1 : Int)), (1412, (-1 : Int)), (1414, (-1 : Int)), (1416, (-1 : Int)), (1420, (-1 : Int)), (1422, (-1 : Int)), (1668, (-1 : Int)), (1669, (-1 : Int)), (1670, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1924, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1932, (-1 : Int)), (1934, (-1 : Int))], none, some (-1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part6_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part6 = erdos1011LPSelectRows (coverPreRows 10 9 477 3 (erdos1011CapUniverse 10 9 5) (erdos1011CandPairs 10 9) (erdos1011CoverCandidates 10 9 5 477)) [97, 98, 99, 102, 106, 107, 109, 110, 111, 112, 113, 114] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part6, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part6_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part7 : List Erdos1011Row := [⟨[(1398, (-1 : Int)), (1416, (-1 : Int)), (1446, (-1 : Int)), (1454, (-1 : Int)), (1462, (-1 : Int)), (1896, (-1 : Int)), (1908, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1928, (-1 : Int)), (1956, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (35, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int)), (428, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part7, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part7,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 1, 0, 1, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part8 : List Erdos1011Row := [⟨[(1270, (-1 : Int)), (1285, (-1 : Int)), (1288, (-1 : Int)), (1289, (-1 : Int)), (1293, (-1 : Int)), (1765, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1780, (-1 : Int)), (1781, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1797, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int)), (237, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part8, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part8,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 1, 0, 2, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part9 : List Erdos1011Row := [⟨[(1206, (-1 : Int)), (1398, (-1 : Int)), (1416, (-1 : Int)), (1462, (-1 : Int)), (1701, (-1 : Int)), (1704, (-1 : Int)), (1705, (-1 : Int)), (1709, (-1 : Int)), (1716, (-1 : Int)), (1717, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1721, (-1 : Int)), (1896, (-1 : Int)), (1908, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1928, (-1 : Int)), (1960, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (35, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (68, (-1 : Int)), (79, (-1 : Int)), (173, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part9, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part9,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 1, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part10 : List Erdos1011Row := [⟨[(1165, (-1 : Int)), (1270, (-1 : Int)), (1293, (-1 : Int)), (1416, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1765, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1780, (-1 : Int)), (1781, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1797, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1928, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (57, (-1 : Int)), (89, (-1 : Int)), (237, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part10, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part10,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 2, 0, 2, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part11 : List Erdos1011Row := [⟨[(1165, (-1 : Int)), (1270, (-1 : Int)), (1293, (-1 : Int)), (1416, (-1 : Int)), (1645, (-1 : Int)), (1654, (-1 : Int)), (1677, (-1 : Int)), (1702, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1773, (-1 : Int)), (1782, (-1 : Int)), (1805, (-1 : Int)), (1896, (-1 : Int)), (1908, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1928, (-1 : Int)), (1956, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (38, (-1 : Int)), (46, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int)), (237, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part11, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part11,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 2, 0, 2, 1, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part12 : List Erdos1011Row := [⟨[(1161, (-1 : Int)), (1270, (-1 : Int)), (1285, (-1 : Int)), (1289, (-1 : Int)), (1293, (-1 : Int)), (1645, (-1 : Int)), (1654, (-1 : Int)), (1669, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1702, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1773, (-1 : Int)), (1782, (-1 : Int)), (1797, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1908, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1956, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (4, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (27, (-1 : Int)), (29, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (46, (-1 : Int)), (58, (-1 : Int)), (79, (-1 : Int)), (237, (1 : Int)), (376, (1 : Int)), (424, (1 : Int)), (440, (1 : Int))], none, some (3 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part12, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part12,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 1)
  apply cover_colour_mem (col := [0, 1, 2, 1, 0, 1, 0, 2, 1, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse1 : List Erdos1011Row := (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part0 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part1 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part2 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part3 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part4 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part5 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part6 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part7 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part8 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part9 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part10 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part11 ++ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part12))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_subset : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part0 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part1 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part2 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part3 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part4 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part5 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part6 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part7 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part8 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part9 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part10 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part11 ++ erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part12)))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part11_sub r h
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_part12_sub r hr
#print axioms erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_subset
end ProofLab.Erdos1011N41
