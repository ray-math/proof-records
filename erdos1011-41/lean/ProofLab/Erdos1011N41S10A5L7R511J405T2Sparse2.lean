import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(25, (1 : Int)), (137, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part0_eq : erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 511 405 2) [0, 36, 38, 64, 75, 85, 100, 110, 111, 159, 163, 164, 184, 205, 220, 236, 241, 244, 251, 256, 259, 260, 263, 268] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part1 : List Erdos1011Row := [⟨[(37, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part1_eq : erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 511 405 2) [270, 276, 284, 285, 289, 291, 300, 325, 340, 356, 361, 362, 371, 377, 379, 388, 391, 396, 404, 405, 409, 411, 418, 420] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part2 : List Erdos1011Row := [⟨[(68, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (629, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (629, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part2_eq : erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 511 405 2) [430, 438, 454, 457, 465, 483, 484, 498, 503, 508, 511, 525, 536, 617, 640, 641, 646, 648, 655, 656, 661, 662, 669, 676] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part2, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part3 : List Erdos1011Row := [⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part3_eq : erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part3 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 511 405 2) [679, 681, 682, 685, 686, 687, 689, 690, 696, 697, 701, 702, 705, 706, 712, 715, 718, 720, 725, 728, 730, 733, 735, 740] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part3, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part4 : List Erdos1011Row := [⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(740, (1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part4_eq : erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part4 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 511 405 2) [743, 747, 751, 752, 756, 761, 768, 776, 787, 798, 805, 808, 819, 830, 834, 841, 844, 850, 855, 861, 866, 869, 873, 880] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part4, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part5 : List Erdos1011Row := [⟨[(79, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(868, (1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (885, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part5_eq : erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part5 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 511 405 2) [884, 888, 899, 902, 910, 913, 916, 920, 924, 927, 938, 942, 960, 961, 966, 981, 992, 1003, 1010, 1013, 1024, 1035, 1039, 1046] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part5, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part6 : List Erdos1011Row := [⟨[(18, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part6_eq : erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part6 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 511 405 2) [1049, 1053, 1055, 1060, 1066, 1071, 1078, 1089, 1093, 1100, 1104, 1107, 1111, 1115, 1118, 1125, 1129, 1136, 1143, 1147, 1154, 1165, 1169, 1176] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part6, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part7 : List Erdos1011Row := [⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part7_eq : erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part7 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 511 405 2) [1178, 1190, 1200, 1201, 1207, 1219, 1222, 1236, 1248, 1251, 1252, 1269, 1270, 1276, 1277, 1287, 1291, 1292, 1301, 1310, 1313, 1320, 1327, 1328] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part7, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part8 : List Erdos1011Row := [⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(505, (2 : Int)), (614, (2 : Int)), (620, (2 : Int)), (622, (2 : Int)), (644, (2 : Int)), (646, (2 : Int)), (652, (2 : Int)), (654, (2 : Int)), (676, (2 : Int)), (678, (2 : Int)), (684, (2 : Int)), (686, (2 : Int)), (761, (2 : Int)), (889, (2 : Int)), (1001, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-18 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part8_eq : erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part8 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 511 405 2) [1331, 1349, 1350, 1353, 1360, 1372, 1423, 1605, 1606, 1607, 1609, 1610, 1611, 1612, 1613, 1614] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part8, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part9 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (78, (-1 : Int)), (182, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (422, (1 : Int)), (428, (1 : Int)), (430, (1 : Int)), (438, (1 : Int)), (550, (1 : Int)), (556, (1 : Int)), (558, (1 : Int)), (566, (1 : Int)), (680, (1 : Int)), (692, (1 : Int)), (694, (1 : Int)), (696, (1 : Int)), (804, (1 : Int)), (806, (1 : Int)), (808, (1 : Int)), (812, (1 : Int)), (814, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (932, (1 : Int)), (934, (1 : Int)), (936, (1 : Int)), (940, (1 : Int)), (942, (1 : Int)), (948, (1 : Int)), (950, (1 : Int)), (952, (1 : Int)), (1060, (1 : Int)), (1062, (1 : Int)), (1064, (1 : Int)), (1068, (1 : Int)), (1076, (1 : Int))], none, some (37 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part9, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part9,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 0, 0, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part10 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (141, (1 : Int)), (262, (1 : Int)), (268, (1 : Int)), (269, (1 : Int)), (270, (1 : Int)), (390, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (518, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (645, (1 : Int)), (648, (1 : Int)), (649, (1 : Int)), (653, (1 : Int)), (772, (1 : Int)), (773, (1 : Int)), (774, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (900, (1 : Int)), (901, (1 : Int)), (902, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (908, (1 : Int)), (909, (1 : Int)), (910, (1 : Int)), (1028, (1 : Int)), (1029, (1 : Int)), (1030, (1 : Int)), (1032, (1 : Int)), (1036, (1 : Int))], none, some (37 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part10, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part10,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 2, 1, 0, 0, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part11 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (59, (-1 : Int)), (78, (-1 : Int)), (246, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (374, (1 : Int)), (422, (1 : Int)), (428, (1 : Int)), (430, (1 : Int)), (438, (1 : Int)), (502, (1 : Int)), (550, (1 : Int)), (556, (1 : Int)), (558, (1 : Int)), (566, (1 : Int)), (629, (1 : Int)), (632, (1 : Int)), (633, (1 : Int)), (680, (1 : Int)), (696, (1 : Int)), (756, (1 : Int)), (757, (1 : Int)), (758, (1 : Int)), (760, (1 : Int)), (761, (1 : Int)), (804, (1 : Int)), (806, (1 : Int)), (808, (1 : Int)), (812, (1 : Int)), (814, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (884, (1 : Int)), (885, (1 : Int)), (886, (1 : Int)), (888, (1 : Int)), (889, (1 : Int)), (932, (1 : Int)), (934, (1 : Int)), (936, (1 : Int)), (940, (1 : Int)), (942, (1 : Int)), (948, (1 : Int)), (950, (1 : Int)), (952, (1 : Int)), (1012, (1 : Int)), (1013, (1 : Int)), (1014, (1 : Int)), (1016, (1 : Int)), (1060, (1 : Int)), (1062, (1 : Int)), (1064, (1 : Int)), (1068, (1 : Int)), (1076, (1 : Int))], none, some (54 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part11, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part11,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 2, 1, 2, 0, 0, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part12 : List Erdos1011Row := [⟨[(7, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (68, (-1 : Int)), (137, (1 : Int)), (246, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (365, (1 : Int)), (389, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (486, (1 : Int)), (492, (1 : Int)), (493, (1 : Int)), (494, (1 : Int)), (502, (1 : Int)), (516, (1 : Int)), (517, (1 : Int)), (518, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (550, (1 : Int)), (556, (1 : Int)), (558, (1 : Int)), (566, (1 : Int)), (617, (1 : Int)), (629, (1 : Int)), (633, (1 : Int)), (649, (1 : Int)), (744, (1 : Int)), (745, (1 : Int)), (756, (1 : Int)), (757, (1 : Int)), (758, (1 : Int)), (760, (1 : Int)), (761, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (804, (1 : Int)), (806, (1 : Int)), (808, (1 : Int)), (812, (1 : Int)), (814, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (869, (1 : Int)), (873, (1 : Int)), (877, (1 : Int)), (885, (1 : Int)), (889, (1 : Int)), (901, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (996, (1 : Int)), (997, (1 : Int)), (998, (1 : Int)), (1000, (1 : Int)), (1001, (1 : Int)), (1004, (1 : Int)), (1005, (1 : Int)), (1006, (1 : Int)), (1012, (1 : Int)), (1013, (1 : Int)), (1014, (1 : Int)), (1016, (1 : Int)), (1028, (1 : Int)), (1029, (1 : Int)), (1030, (1 : Int)), (1032, (1 : Int)), (1036, (1 : Int)), (1060, (1 : Int)), (1062, (1 : Int)), (1064, (1 : Int)), (1068, (1 : Int)), (1076, (1 : Int))], none, some (79 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part12, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part12,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 2, 1, 2, 1, 2, 0, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part13 : List Erdos1011Row := [⟨[(13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (137, (1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (365, (1 : Int)), (389, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (493, (1 : Int)), (517, (1 : Int)), (521, (1 : Int)), (525, (1 : Int)), (617, (1 : Int)), (629, (1 : Int)), (633, (1 : Int)), (649, (1 : Int)), (741, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (757, (1 : Int)), (761, (1 : Int)), (773, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (869, (1 : Int)), (873, (1 : Int)), (877, (1 : Int)), (885, (1 : Int)), (889, (1 : Int)), (901, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (997, (1 : Int)), (1001, (1 : Int)), (1005, (1 : Int)), (1013, (1 : Int)), (1029, (1 : Int))], none, some (37 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part13, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part13,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 2, 1, 2, 1, 2, 2, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l7_R511J405t2_sparse2 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part0 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part1 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part2 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part3 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part4 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part5 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part6 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part7 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part8 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part9 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part10 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part11 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part12 ++ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part13)))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2, r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part0 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part1 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part2 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part3 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part4 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part5 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part6 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part7 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part8 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part9 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part10 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part11 ++ (erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part12 ++ erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part13))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part12_sub r h
  exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_part13_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R511J405t2_sparse2_subset
end ProofLab.Erdos1011N41
