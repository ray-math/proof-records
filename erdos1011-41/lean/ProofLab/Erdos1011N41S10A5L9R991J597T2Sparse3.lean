import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(4, (1 : Int)), (5, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (8, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(27, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (134, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (140, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (244, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part0_eq : erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part0 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 991 597 2) [0, 1, 5, 8, 21, 33, 36, 58, 64, 70, 82, 94, 100, 110, 116, 146, 154, 160, 161, 162, 219, 220, 227, 233] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part0, r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part1 : List Erdos1011Row := [⟨[(57, (1 : Int)), (260, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (372, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (388, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part1_eq : erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part1 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 991 597 2) [248, 250, 255, 258, 263, 270, 273, 274, 280, 281, 282, 284, 285, 298, 300, 308, 311, 312, 314, 319, 320, 322, 324, 326] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part1, r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part2 : List Erdos1011Row := [⟨[(16, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part2_eq : erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part2 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 991 597 2) [331, 339, 346, 355, 358, 371, 381, 395, 412, 420, 425, 436, 455, 470, 474, 482, 499, 517, 518, 524, 531, 546, 549, 550] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part2, r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part3 : List Erdos1011Row := [⟨[(19, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part3_eq : erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part3 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 991 597 2) [558, 574, 600, 603, 604, 614, 617, 625, 626, 639, 642, 643, 656, 659, 668, 672, 675, 683, 685, 689, 691, 694, 699, 704] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part3, r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part4 : List Erdos1011Row := [⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(134, (2 : Int)), (140, (2 : Int)), (142, (2 : Int)), (260, (2 : Int)), (262, (2 : Int)), (268, (2 : Int)), (270, (2 : Int)), (388, (2 : Int)), (390, (2 : Int)), (396, (2 : Int)), (398, (2 : Int)), (697, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-24 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part4_eq : erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part4 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 991 597 2) [705, 709, 711, 714, 719, 723, 736, 737, 741, 743, 755, 757, 759, 765, 768, 770, 773, 776, 783, 787, 798, 853, 1035, 1036] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part4, r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part5 : List Erdos1011Row := [⟨[(9, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part5_eq : erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part5 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 991 597 2) [1037, 1039, 1040, 1042, 1043, 1044] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part5, r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part6 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (6, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (17, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (29, (-1 : Int)), (35, (-1 : Int)), (37, (-1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (57, (-1 : Int)), (69, (-1 : Int)), (374, (1 : Int)), (392, (1 : Int)), (422, (1 : Int)), (428, (1 : Int)), (430, (1 : Int)), (438, (1 : Int)), (870, (1 : Int)), (876, (1 : Int)), (878, (1 : Int)), (886, (1 : Int)), (900, (1 : Int)), (902, (1 : Int)), (904, (1 : Int)), (908, (1 : Int)), (910, (1 : Int)), (934, (1 : Int)), (940, (1 : Int)), (942, (1 : Int)), (950, (1 : Int))], none, some (18 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part6, r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part6,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 1, 0, 1, 2, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part7 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (6, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (29, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (58, (-1 : Int)), (69, (-1 : Int)), (237, (1 : Int)), (246, (1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (742, (1 : Int)), (748, (1 : Int)), (749, (1 : Int)), (750, (1 : Int)), (758, (1 : Int)), (772, (1 : Int)), (773, (1 : Int)), (774, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int))], none, some (18 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part7, r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part7,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 1, 0, 2, 1, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part8 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (46, (-1 : Int)), (58, (-1 : Int)), (79, (-1 : Int)), (237, (1 : Int)), (246, (1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (621, (1 : Int)), (630, (1 : Int)), (645, (1 : Int)), (648, (1 : Int)), (649, (1 : Int)), (653, (1 : Int)), (678, (1 : Int)), (684, (1 : Int)), (685, (1 : Int)), (686, (1 : Int)), (694, (1 : Int)), (749, (1 : Int)), (758, (1 : Int)), (773, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (872, (1 : Int)), (884, (1 : Int)), (886, (1 : Int)), (888, (1 : Int)), (904, (1 : Int)), (932, (1 : Int)), (934, (1 : Int)), (936, (1 : Int)), (940, (1 : Int)), (942, (1 : Int)), (948, (1 : Int)), (950, (1 : Int)), (952, (1 : Int))], none, some (35 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part8, r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part8,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 1, 0, 2, 1, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l9_R991J597t2_sparse3 : List Erdos1011Row := (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part0 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part1 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part2 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part3 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part4 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part5 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part6 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part7 ++ erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part8))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_subset : ∀ r ∈ erdos1011LP_n41_s10a5l9_R991J597t2_sparse3, r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part0 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part1 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part2 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part3 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part4 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part5 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part6 ++ (erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part7 ++ erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part8)))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part7_sub r h
  exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_part8_sub r hr
#print axioms erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_subset
end ProofLab.Erdos1011N41
