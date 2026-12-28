import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (59, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (166, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (172, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part0_eq : erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 447 405 3) [0, 36, 38, 49, 64, 75, 85, 100, 103, 110, 111, 163, 172, 176, 184, 241, 256, 259, 270, 276, 284, 289, 300, 361] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part1 : List Erdos1011Row := [⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(516, (1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part1_eq : erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 447 405 3) [376, 383, 388, 390, 396, 404, 411, 420, 497, 506, 520, 528, 529, 545, 550, 555, 563, 566, 577, 583, 586, 587, 592, 599] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part2 : List Erdos1011Row := [⟨[(17, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part2_eq : erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 447 405 3) [617, 627, 638, 640, 648, 650, 664, 679, 681, 689, 694, 704, 721, 722, 728, 729, 730, 733, 737, 743, 763, 778, 782, 790] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part2, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part3 : List Erdos1011Row := [⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part3_eq : erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part3 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 447 405 3) [808, 830, 832, 836, 844, 850, 858, 864, 869, 875, 888, 902, 916, 927, 942, 960, 968, 983, 987, 995, 1013, 1035, 1037, 1044] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part3, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part4 : List Erdos1011Row := [⟨[(18, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part4_eq : erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part4 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 447 405 3) [1049, 1058, 1063, 1074, 1080, 1085, 1093, 1107, 1121, 1132, 1147, 1159, 1162, 1178, 1201, 1204, 1210, 1223, 1245, 1251, 1264, 1272, 1283, 1291] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part4, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part5 : List Erdos1011Row := [⟨[(58, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(166, (1 : Int)), (172, (1 : Int)), (505, (1 : Int)), (568, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (644, (1 : Int)), (678, (3 : Int)), (684, (3 : Int)), (686, (2 : Int)), (761, (1 : Int)), (824, (1 : Int)), (889, (1 : Int)), (952, (1 : Int)), (1001, (1 : Int)), (1013, (1 : Int)), (1016, (1 : Int)), (1064, (1 : Int)), (1076, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-20 : Int)⟩,
    ⟨[(166, (1 : Int)), (172, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (644, (1 : Int)), (678, (3 : Int)), (684, (3 : Int)), (686, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-26 : Int)⟩,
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
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part5_eq : erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part5 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 447 405 3) [1306, 1313, 1331, 1344, 1349, 1354, 1371, 1372, 1445, 1446, 1605, 1606, 1607, 1609, 1610, 1611, 1612, 1613, 1614] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part5, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part6 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (182, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (422, (1 : Int)), (428, (1 : Int)), (430, (1 : Int)), (438, (1 : Int)), (550, (1 : Int)), (556, (1 : Int)), (558, (1 : Int)), (566, (1 : Int)), (621, (1 : Int)), (630, (1 : Int)), (645, (1 : Int)), (648, (1 : Int)), (649, (1 : Int)), (653, (1 : Int)), (694, (1 : Int)), (742, (1 : Int)), (748, (1 : Int)), (749, (1 : Int)), (750, (1 : Int)), (758, (1 : Int)), (772, (1 : Int)), (773, (1 : Int)), (774, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (806, (1 : Int)), (812, (1 : Int)), (814, (1 : Int)), (822, (1 : Int)), (870, (1 : Int)), (876, (1 : Int)), (877, (1 : Int)), (878, (1 : Int)), (886, (1 : Int)), (900, (1 : Int)), (901, (1 : Int)), (902, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (908, (1 : Int)), (909, (1 : Int)), (910, (1 : Int)), (934, (1 : Int)), (940, (1 : Int)), (942, (1 : Int)), (950, (1 : Int)), (998, (1 : Int)), (1004, (1 : Int)), (1005, (1 : Int)), (1006, (1 : Int)), (1014, (1 : Int)), (1028, (1 : Int)), (1029, (1 : Int)), (1030, (1 : Int)), (1032, (1 : Int)), (1036, (1 : Int)), (1062, (1 : Int)), (1068, (1 : Int))], none, some (65 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part6, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part6,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 0, 0, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part7 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (141, (1 : Int)), (262, (1 : Int)), (268, (1 : Int)), (269, (1 : Int)), (270, (1 : Int)), (390, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (518, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (645, (1 : Int)), (648, (1 : Int)), (649, (1 : Int)), (653, (1 : Int)), (772, (1 : Int)), (773, (1 : Int)), (774, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (900, (1 : Int)), (901, (1 : Int)), (902, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (908, (1 : Int)), (909, (1 : Int)), (910, (1 : Int)), (1028, (1 : Int)), (1029, (1 : Int)), (1030, (1 : Int)), (1032, (1 : Int)), (1036, (1 : Int))], none, some (37 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part7, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part7,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 2, 1, 0, 0, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l7_R447J405t3_sparse5 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part0 ++ (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part1 ++ (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part2 ++ (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part3 ++ (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part4 ++ (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part5 ++ (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part6 ++ erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part7)))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t3_sparse5, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part0 ++ (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part1 ++ (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part2 ++ (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part3 ++ (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part4 ++ (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part5 ++ (erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part6 ++ erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part7))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part6_sub r h
  exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_part7_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_subset
end ProofLab.Erdos1011N41
