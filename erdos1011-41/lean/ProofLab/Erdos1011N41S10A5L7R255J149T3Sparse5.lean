import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (24, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (17, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (36, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (36, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (37, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (14 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part0_eq : erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 3) [0, 3, 5, 15, 26, 36, 37, 54, 58, 64, 66, 67, 75, 85, 86, 90, 94, 100, 110, 127, 184, 275, 283, 290] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part1 : List Erdos1011Row := [⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (364, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (388, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (420, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part1_eq : erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 3) [299, 315, 323, 325, 339, 354, 356, 364, 371, 379, 393, 419, 438, 453, 457, 467, 482, 499, 502, 504, 507, 511, 519, 525] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part2 : List Erdos1011Row := [⟨[(5, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(628, (1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part2_eq : erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 3) [533, 544, 551, 563, 576, 590, 601, 616, 638, 640, 648, 650, 657, 658, 664, 679, 681, 685, 686, 687, 689, 696, 704, 718] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part2, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part3 : List Erdos1011Row := [⟨[(26, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part3_eq : erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part3 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 3) [724, 725, 726, 743, 763, 778, 782, 790, 807, 829, 830, 832, 836, 844, 850, 858, 869, 875, 891, 901, 915, 926, 940, 968] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part3, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part4 : List Erdos1011Row := [⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part4_eq : erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part4 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 3) [969, 970, 983, 984, 985, 987, 998, 1012, 1031, 1034, 1037, 1038, 1039, 1041, 1051, 1055, 1066, 1074, 1076, 1080, 1096, 1102, 1103, 1104] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part4, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part5 : List Erdos1011Row := [⟨[(940, (1 : Int)), (36, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part5_eq : erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part5 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 3) [1119, 1128, 1131, 1145, 1178, 1194, 1197, 1199, 1200, 1203, 1210, 1225, 1241, 1245, 1247, 1250, 1266, 1267, 1268, 1272, 1279, 1291, 1301, 1313] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part5, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part6 : List Erdos1011Row := [⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(358, (1 : Int)), (364, (1 : Int)), (388, (1 : Int)), (420, (1 : Int)), (505, (2 : Int)), (614, (1 : Int)), (620, (1 : Int)), (644, (1 : Int)), (676, (1 : Int)), (761, (2 : Int)), (870, (3 : Int)), (876, (3 : Int)), (878, (2 : Int)), (889, (2 : Int)), (900, (3 : Int)), (902, (2 : Int)), (908, (2 : Int)), (910, (1 : Int)), (932, (3 : Int)), (934, (2 : Int)), (940, (2 : Int)), (942, (1 : Int)), (1001, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(505, (2 : Int)), (761, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (889, (2 : Int)), (900, (2 : Int)), (932, (2 : Int)), (1001, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-18 : Int)⟩,
    ⟨[(505, (1 : Int)), (761, (1 : Int)), (870, (2 : Int)), (876, (2 : Int)), (889, (1 : Int)), (900, (2 : Int)), (932, (2 : Int)), (1001, (1 : Int)), (1013, (1 : Int)), (1016, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-20 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part6_eq : erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part6 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 3) [1330, 1352, 1444, 1465, 1466, 1605, 1606, 1608, 1609, 1610] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part6, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part7 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (35, (-1 : Int)), (47, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int)), (182, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (365, (1 : Int)), (374, (1 : Int)), (389, (1 : Int)), (392, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (438, (1 : Int)), (486, (1 : Int)), (492, (1 : Int)), (493, (1 : Int)), (494, (1 : Int)), (502, (1 : Int)), (516, (1 : Int)), (517, (1 : Int)), (518, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (550, (1 : Int)), (556, (1 : Int)), (558, (1 : Int)), (566, (1 : Int)), (621, (1 : Int)), (630, (1 : Int)), (645, (1 : Int)), (648, (1 : Int)), (649, (1 : Int)), (653, (1 : Int)), (694, (1 : Int)), (742, (1 : Int)), (748, (1 : Int)), (749, (1 : Int)), (750, (1 : Int)), (758, (1 : Int)), (772, (1 : Int)), (773, (1 : Int)), (774, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (806, (1 : Int)), (812, (1 : Int)), (814, (1 : Int)), (822, (1 : Int)), (877, (1 : Int)), (886, (1 : Int)), (901, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (950, (1 : Int)), (998, (1 : Int)), (1004, (1 : Int)), (1005, (1 : Int)), (1006, (1 : Int)), (1014, (1 : Int)), (1028, (1 : Int)), (1029, (1 : Int)), (1030, (1 : Int)), (1032, (1 : Int)), (1036, (1 : Int)), (1062, (1 : Int)), (1068, (1 : Int))], none, some (71 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part7, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part7,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 0, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l7_R255J149t3_sparse5 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part0 ++ (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part1 ++ (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part2 ++ (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part3 ++ (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part4 ++ (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part5 ++ (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part6 ++ erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part7)))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t3_sparse5, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part0 ++ (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part1 ++ (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part2 ++ (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part3 ++ (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part4 ++ (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part5 ++ (erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part6 ++ erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part7))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part6_sub r h
  exact erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_part7_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_subset
end ProofLab.Erdos1011N41
