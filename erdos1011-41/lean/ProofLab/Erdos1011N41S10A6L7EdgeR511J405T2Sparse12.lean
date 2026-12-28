import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (184, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part0_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part0 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 511 405 2) [0, 3, 8, 36, 49, 64, 75, 85, 100, 110, 111, 121, 122, 123, 159, 160, 180, 185, 201, 203, 207, 234, 237, 238] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part0, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part1 : List Erdos1011Row := [⟨[(57, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (296, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part1_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part1 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 511 405 2) [242, 249, 253, 255, 259, 264, 266, 267, 272, 275, 280, 285, 287, 296, 302, 321, 323, 327, 335, 352, 354, 358, 362, 365] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part1, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part2 : List Erdos1011Row := [⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part2_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part2 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 511 405 2) [372, 373, 375, 376, 386, 393, 400, 407, 412, 414, 422, 434, 450, 453, 461, 464, 478, 479, 510, 517, 524, 535, 542, 546] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part2, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part3 : List Erdos1011Row := [⟨[(57, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(548, (1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part3_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part3 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 511 405 2) [553, 559, 564, 567, 568, 569, 576, 579, 587, 595, 598, 599, 601, 608, 613, 623, 634, 636, 644, 650, 651, 652, 654, 675] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part3, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part4 : List Erdos1011Row := [⟨[(5, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(686, (1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(772, (1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part4_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part4 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 511 405 2) [677, 683, 685, 686, 690, 698, 700, 708, 712, 714, 716, 720, 724, 727, 728, 729, 731, 733, 739, 747, 778, 827, 832, 842] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part4, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part5 : List Erdos1011Row := [⟨[(57, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part5_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part5 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 511 405 2) [849, 854, 860, 867, 871, 878, 884, 889, 898, 904, 912, 923, 936, 948, 964, 983, 1008, 1037, 1040, 1047, 1054, 1059, 1065, 1076] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part5, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part6 : List Erdos1011Row := [⟨[(38, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part6_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part6 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 511 405 2) [1092, 1105, 1109, 1117, 1128, 1137, 1148, 1153, 1174, 1199, 1206, 1222, 1247, 1272, 1284, 1291, 1295, 1306, 1317, 1325, 1333, 1344, 1351, 1358] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part6, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part7 : List Erdos1011Row := [⟨[(57, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(614, (2 : Int)), (620, (2 : Int)), (622, (2 : Int)), (644, (2 : Int)), (646, (2 : Int)), (652, (2 : Int)), (654, (2 : Int)), (676, (2 : Int)), (678, (2 : Int)), (684, (2 : Int)), (686, (2 : Int)), (1017, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-18 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part7_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part7 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 511 405 2) [1360, 1369, 1376, 1384, 1395, 1401, 1413, 1430, 1444, 1450, 1467, 1533, 1713, 1714, 1715, 1717, 1718, 1719, 1720, 1722] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part7, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part8 : List Erdos1011Row := [⟨[(1636, (1 : Int)), (1637, (1 : Int)), (1638, (1 : Int)), (1640, (1 : Int)), (1641, (1 : Int)), (1644, (1 : Int)), (1645, (1 : Int)), (1646, (1 : Int)), (1652, (1 : Int)), (1653, (1 : Int)), (1654, (1 : Int)), (1656, (1 : Int)), (1657, (1 : Int)), (1668, (1 : Int)), (1669, (1 : Int)), (1670, (1 : Int)), (1672, (1 : Int)), (1673, (1 : Int)), (1676, (1 : Int)), (1677, (1 : Int)), (1678, (1 : Int)), (1700, (1 : Int)), (1702, (1 : Int)), (1704, (1 : Int)), (1708, (1 : Int)), (1710, (1 : Int)), (1716, (1 : Int)), (1718, (1 : Int)), (1720, (1 : Int)), (1764, (1 : Int)), (1765, (1 : Int)), (1766, (1 : Int)), (1768, (1 : Int)), (1769, (1 : Int)), (1772, (1 : Int)), (1773, (1 : Int)), (1774, (1 : Int)), (1780, (1 : Int)), (1781, (1 : Int)), (1782, (1 : Int)), (1784, (1 : Int)), (1785, (1 : Int)), (1796, (1 : Int)), (1797, (1 : Int)), (1798, (1 : Int)), (1800, (1 : Int)), (1801, (1 : Int)), (1804, (1 : Int)), (1805, (1 : Int)), (1806, (1 : Int)), (1828, (1 : Int)), (1830, (1 : Int)), (1832, (1 : Int)), (1836, (1 : Int)), (1838, (1 : Int)), (1844, (1 : Int)), (1846, (1 : Int)), (1848, (1 : Int)), (1892, (1 : Int)), (1893, (1 : Int)), (1894, (1 : Int)), (1896, (1 : Int)), (1897, (1 : Int)), (1900, (1 : Int)), (1901, (1 : Int)), (1902, (1 : Int)), (1908, (1 : Int)), (1909, (1 : Int)), (1910, (1 : Int)), (1912, (1 : Int)), (1913, (1 : Int)), (1924, (1 : Int)), (1925, (1 : Int)), (1926, (1 : Int)), (1928, (1 : Int)), (1929, (1 : Int)), (1932, (1 : Int)), (1933, (1 : Int)), (1934, (1 : Int)), (1956, (1 : Int)), (1958, (1 : Int)), (1960, (1 : Int)), (1964, (1 : Int)), (1966, (1 : Int)), (1972, (1 : Int)), (1974, (1 : Int)), (1976, (1 : Int)), (2020, (1 : Int)), (2021, (1 : Int)), (2022, (1 : Int)), (2024, (1 : Int)), (2025, (1 : Int)), (2028, (1 : Int)), (2029, (1 : Int)), (2030, (1 : Int)), (2036, (1 : Int)), (2037, (1 : Int)), (2038, (1 : Int)), (2040, (1 : Int)), (2041, (1 : Int)), (2052, (1 : Int)), (2053, (1 : Int)), (2054, (1 : Int)), (2056, (1 : Int)), (2057, (1 : Int)), (2060, (1 : Int)), (2061, (1 : Int)), (2062, (1 : Int)), (2084, (1 : Int)), (2086, (1 : Int)), (2088, (1 : Int)), (2092, (1 : Int)), (2094, (1 : Int)), (2100, (1 : Int)), (2102, (1 : Int)), (2104, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1669, (1 : Int)), (645, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1673, (1 : Int)), (649, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1704, (1 : Int)), (680, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1796, (1 : Int)), (772, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1797, (1 : Int)), (773, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1798, (1 : Int)), (774, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1800, (1 : Int)), (776, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1801, (1 : Int)), (777, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1804, (1 : Int)), (780, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1830, (1 : Int)), (806, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1832, (1 : Int)), (808, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1836, (1 : Int)), (812, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1848, (1 : Int)), (824, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1910, (1 : Int)), (886, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part8_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part8 = erdos1011LPSelectRows (coverPreRows 10 7 511 2 (erdos1011CapUniverse 10 7 6) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 6 511)) [0, 15, 18, 20, 24, 28, 29, 36, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 57, 58, 65, 69] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part8, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part8_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part9 : List Erdos1011Row := [⟨[(1925, (1 : Int)), (901, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1926, (1 : Int)), (902, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1960, (1 : Int)), (936, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2022, (1 : Int)), (998, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2028, (1 : Int)), (1004, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2030, (1 : Int)), (1006, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2038, (1 : Int)), (1014, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2052, (1 : Int)), (1028, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2054, (1 : Int)), (1030, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2056, (1 : Int)), (1032, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2057, (1 : Int)), (1033, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2060, (1 : Int)), (1036, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part9_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part9 = erdos1011LPSelectRows (coverPreRows 10 7 511 2 (erdos1011CapUniverse 10 7 6) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 6 511)) [73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 90, 93, 94, 95, 98, 101, 102, 103, 104, 105, 106] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part9, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part9_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part10 : List Erdos1011Row := [⟨[(2061, (1 : Int)), (1037, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2062, (1 : Int)), (1038, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2084, (1 : Int)), (1060, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2086, (1 : Int)), (1062, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2088, (1 : Int)), (1064, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2094, (1 : Int)), (1070, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2102, (1 : Int)), (1078, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2104, (1 : Int)), (1080, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part10_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part10 = erdos1011LPSelectRows (coverPreRows 10 7 511 2 (erdos1011CapUniverse 10 7 6) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 6 511)) [107, 108, 109, 110, 111, 112, 113, 114, 115, 116] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part10, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part10_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part11 : List Erdos1011Row := [⟨[(1702, (-1 : Int)), (1708, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1830, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1846, (-1 : Int)), (1958, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1974, (-1 : Int)), (2086, (-1 : Int)), (2092, (-1 : Int)), (2094, (-1 : Int)), (2102, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (35, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (182, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (422, (1 : Int)), (428, (1 : Int)), (430, (1 : Int)), (438, (1 : Int)), (550, (1 : Int)), (556, (1 : Int)), (558, (1 : Int)), (566, (1 : Int))], none, some (12 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part11, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part11,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 0, 0, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part12 : List Erdos1011Row := [⟨[(1704, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1828, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1956, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2084, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2094, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (78, (-1 : Int)), (182, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (422, (1 : Int)), (428, (1 : Int)), (430, (1 : Int)), (438, (1 : Int)), (550, (1 : Int)), (556, (1 : Int)), (558, (1 : Int)), (566, (1 : Int))], none, some (12 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part12, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part12,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 0, 0, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part13 : List Erdos1011Row := [⟨[(1645, (-1 : Int)), (1654, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1718, (-1 : Int)), (1766, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1782, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1830, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1846, (-1 : Int)), (1894, (-1 : Int)), (1900, (-1 : Int)), (1901, (-1 : Int)), (1902, (-1 : Int)), (1910, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1958, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1974, (-1 : Int)), (2022, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2038, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2086, (-1 : Int)), (2092, (-1 : Int)), (2094, (-1 : Int)), (2102, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (182, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (422, (1 : Int)), (428, (1 : Int)), (430, (1 : Int)), (438, (1 : Int)), (550, (1 : Int)), (556, (1 : Int)), (558, (1 : Int)), (566, (1 : Int))], none, some (12 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part13, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part13,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 0, 0, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part14 : List Erdos1011Row := [⟨[(1670, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1798, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1926, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (2054, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (36, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (141, (1 : Int)), (262, (1 : Int)), (268, (1 : Int)), (269, (1 : Int)), (270, (1 : Int)), (390, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (518, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int))], none, some (12 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part14_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part14, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part14,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 2, 1, 0, 0, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part15 : List Erdos1011Row := [⟨[(1653, (-1 : Int)), (1656, (-1 : Int)), (1657, (-1 : Int)), (1704, (-1 : Int)), (1720, (-1 : Int)), (1765, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1781, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1797, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1832, (-1 : Int)), (1848, (-1 : Int)), (1893, (-1 : Int)), (1896, (-1 : Int)), (1897, (-1 : Int)), (1901, (-1 : Int)), (1909, (-1 : Int)), (1912, (-1 : Int)), (1913, (-1 : Int)), (1925, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (1960, (-1 : Int)), (1976, (-1 : Int)), (2021, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2037, (-1 : Int)), (2040, (-1 : Int)), (2041, (-1 : Int)), (2053, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2061, (-1 : Int)), (2088, (-1 : Int)), (2104, (-1 : Int)), (2, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (365, (1 : Int)), (389, (1 : Int)), (392, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (493, (1 : Int)), (517, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (525, (1 : Int))], none, some (14 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part15_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part15, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part15,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 1, 2, 2, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part16 : List Erdos1011Row := [⟨[(1645, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1773, (-1 : Int)), (1797, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1901, (-1 : Int)), (1925, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (2029, (-1 : Int)), (2053, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2061, (-1 : Int)), (2, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (35, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (365, (1 : Int)), (389, (1 : Int)), (392, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (493, (1 : Int)), (517, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (525, (1 : Int))], none, some (14 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part16_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part16, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part16,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 1, 2, 2, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part17 : List Erdos1011Row := [⟨[(1654, (-1 : Int)), (1704, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1766, (-1 : Int)), (1774, (-1 : Int)), (1782, (-1 : Int)), (1798, (-1 : Int)), (1806, (-1 : Int)), (1828, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1894, (-1 : Int)), (1902, (-1 : Int)), (1910, (-1 : Int)), (1926, (-1 : Int)), (1934, (-1 : Int)), (1956, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2022, (-1 : Int)), (2030, (-1 : Int)), (2038, (-1 : Int)), (2054, (-1 : Int)), (2062, (-1 : Int)), (2084, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2094, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (16, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (78, (-1 : Int)), (238, (1 : Int)), (262, (1 : Int)), (270, (1 : Int)), (300, (1 : Int)), (302, (1 : Int)), (366, (1 : Int)), (390, (1 : Int)), (398, (1 : Int)), (428, (1 : Int)), (430, (1 : Int)), (494, (1 : Int)), (518, (1 : Int)), (526, (1 : Int)), (556, (1 : Int)), (558, (1 : Int))], none, some (14 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part17_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part17, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part17,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 2, 0, 2, 1, 0, 0, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part18 : List Erdos1011Row := [⟨[(1641, (-1 : Int)), (1656, (-1 : Int)), (1657, (-1 : Int)), (1669, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1720, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1832, (-1 : Int)), (1848, (-1 : Int)), (1893, (-1 : Int)), (1897, (-1 : Int)), (1901, (-1 : Int)), (1908, (-1 : Int)), (1909, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1913, (-1 : Int)), (1925, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2020, (-1 : Int)), (2021, (-1 : Int)), (2022, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2036, (-1 : Int)), (2037, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2041, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2084, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2094, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (28, (-1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (58, (-1 : Int)), (69, (-1 : Int)), (141, (1 : Int)), (184, (1 : Int)), (262, (1 : Int)), (268, (1 : Int)), (269, (1 : Int)), (270, (1 : Int)), (296, (1 : Int)), (312, (1 : Int)), (365, (1 : Int)), (374, (1 : Int)), (397, (1 : Int)), (436, (1 : Int)), (438, (1 : Int)), (440, (1 : Int)), (486, (1 : Int)), (492, (1 : Int)), (493, (1 : Int)), (494, (1 : Int)), (502, (1 : Int)), (518, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (548, (1 : Int)), (550, (1 : Int)), (552, (1 : Int)), (556, (1 : Int)), (558, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int))], none, some (30 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part18_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part18, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part18,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 2, 1, 0, 2, 1, 0, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part0 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part1 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part2 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part3 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part4 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part5 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part6 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part7 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part8 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part9 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part10 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part11 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part12 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part13 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part14 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part15 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part16 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part17 ++ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part18))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part0 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part1 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part2 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part3 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part4 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part5 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part6 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part7 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part8 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part9 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part10 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part11 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part12 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part13 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part14 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part15 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part16 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part17 ++ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part18)))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part17_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_part18_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse12_subset
end ProofLab.Erdos1011N41
