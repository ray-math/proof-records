import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int)), (47, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(57, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (89, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (198, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (204, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part0_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [0, 5, 15, 18, 36, 40, 64, 67, 85, 86, 87, 104, 129, 131, 132, 170, 175, 181, 201, 206, 212, 226, 240, 244] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part1 : List Erdos1011Row := [⟨[(15, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (293, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (296, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part1_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [252, 253, 264, 284, 304, 310, 311, 313, 315, 323, 326, 332, 337, 340, 344, 347, 348, 351, 355, 361, 362, 367, 370, 375] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part2 : List Erdos1011Row := [⟨[(7, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (324, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (328, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part2_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [380, 389, 397, 404, 408, 418, 422, 427, 429, 432, 436, 443, 449, 454, 461, 464, 472, 476, 483, 488, 490, 494, 501, 507] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part3 : List Erdos1011Row := [⟨[(57, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part3_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [512, 528, 534, 538, 539, 552, 567, 571, 579, 590, 609, 628, 636, 642, 647, 656, 671, 672, 691, 694, 696, 703, 715, 716] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part3, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part4 : List Erdos1011Row := [⟨[(46, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (485, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (488, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part4_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part4 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [726, 733, 734, 748, 756, 762, 764, 769, 779, 807, 811, 816, 818, 822, 825, 832, 838, 843, 850, 854, 861, 866, 872, 877] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part4, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part5 : List Erdos1011Row := [⟨[(57, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part5_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [879, 884, 890, 899, 901, 910, 916, 924, 932, 948, 950, 960, 971, 978, 990, 993, 1000, 1008, 1011, 1018, 1022, 1033, 1042, 1049] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part5, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part6 : List Erdos1011Row := [⟨[(57, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part6_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part6 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [1060, 1066, 1076, 1083, 1084, 1092, 1100, 1103, 1110, 1119, 1128, 1135, 1154, 1159, 1164, 1165, 1169, 1170, 1175, 1176, 1178, 1192, 1197, 1205] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part6, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part7 : List Erdos1011Row := [⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part7_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [1216, 1229, 1235, 1254, 1262, 1268, 1273, 1282, 1297, 1298, 1317, 1320, 1322, 1329, 1341, 1342, 1352, 1360, 1374, 1382, 1386, 1387, 1390, 1395] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part7, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part8 : List Erdos1011Row := [⟨[(27, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(772, (1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part8_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part8 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [1397, 1405, 1406, 1431, 1433, 1436, 1437, 1439, 1442, 1444, 1448, 1451, 1458, 1467, 1469, 1476, 1480, 1487, 1492, 1498, 1503, 1505, 1510, 1516] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part8, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part9 : List Erdos1011Row := [⟨[(47, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part9_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part9 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [1525, 1527, 1531, 1532, 1533, 1536, 1542, 1550, 1558, 1574, 1586, 1597, 1604, 1616, 1619, 1626, 1634, 1637, 1644, 1648, 1659, 1668, 1675, 1686] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part9, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part10 : List Erdos1011Row := [⟨[(3, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part10_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part10 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [1692, 1702, 1710, 1726, 1729, 1737, 1758, 1761, 1788, 1792, 1800, 1802, 1803, 1804, 1806, 1808, 1810, 1812, 1813, 1815, 1835, 1851, 1856, 1860] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part10, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part11 : List Erdos1011Row := [⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part11_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part11 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [1867, 1879, 1897, 1929, 1945, 1961, 1973, 1983, 1991, 2005, 2021, 2024, 2030, 2031, 2043, 2046, 2055, 2059, 2064, 2068, 2079, 2097, 2112, 2123] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part11, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part12 : List Erdos1011Row := [⟨[(16, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part12_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part12 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [2124, 2144, 2154, 2158, 2165, 2166, 2168, 2170, 2172, 2180, 2198, 2238, 2241, 2248, 2256, 2259, 2266, 2270, 2281, 2294, 2297, 2308, 2315, 2324] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part12, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part12_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part13 : List Erdos1011Row := [⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part13_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part13 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [2332, 2340, 2348, 2351, 2359, 2367, 2380, 2383, 2398, 2408, 2420, 2432, 2436, 2457, 2459, 2474, 2490, 2501, 2522, 2533, 2545, 2549, 2560, 2565] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part13, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part13_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part14 : List Erdos1011Row := [⟨[(57, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(366, (1 : Int)), (374, (1 : Int)), (457, (2 : Int)), (486, (1 : Int)), (622, (1 : Int)), (630, (1 : Int)), (713, (2 : Int)), (742, (1 : Int)), (876, (1 : Int)), (878, (3 : Int)), (884, (1 : Int)), (886, (3 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (966, (2 : Int)), (968, (2 : Int)), (969, (4 : Int)), (996, (1 : Int)), (998, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(366, (1 : Int)), (374, (1 : Int)), (457, (1 : Int)), (486, (1 : Int)), (622, (1 : Int)), (630, (1 : Int)), (713, (1 : Int)), (742, (1 : Int)), (876, (1 : Int)), (878, (3 : Int)), (884, (1 : Int)), (886, (3 : Int)), (905, (1 : Int)), (937, (1 : Int)), (965, (1 : Int)), (966, (1 : Int)), (968, (1 : Int)), (969, (3 : Int)), (996, (1 : Int)), (998, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-16 : Int)⟩,
    ⟨[(366, (1 : Int)), (374, (1 : Int)), (486, (1 : Int)), (622, (1 : Int)), (630, (1 : Int)), (742, (1 : Int)), (876, (1 : Int)), (878, (3 : Int)), (884, (1 : Int)), (886, (3 : Int)), (969, (2 : Int)), (996, (1 : Int)), (998, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-20 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part14_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part14 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 4) [2581, 2597, 2609, 2613, 2735, 2736, 2737, 2854, 2855, 2856, 2857, 2858, 2859] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part14_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part14, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part14_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part15 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (25, (-1 : Int)), (37, (-1 : Int)), (46, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (173, (1 : Int)), (198, (1 : Int)), (204, (1 : Int)), (205, (1 : Int)), (206, (1 : Int)), (214, (1 : Int)), (248, (1 : Int)), (276, (1 : Int)), (278, (1 : Int)), (280, (1 : Int)), (293, (1 : Int)), (296, (1 : Int)), (297, (1 : Int)), (301, (1 : Int)), (312, (1 : Int)), (324, (1 : Int)), (325, (1 : Int)), (326, (1 : Int)), (328, (1 : Int)), (329, (1 : Int)), (332, (1 : Int)), (333, (1 : Int)), (334, (1 : Int)), (340, (1 : Int)), (342, (1 : Int)), (344, (1 : Int)), (365, (1 : Int)), (390, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (406, (1 : Int)), (429, (1 : Int)), (454, (1 : Int)), (460, (1 : Int)), (461, (1 : Int)), (462, (1 : Int)), (470, (1 : Int)), (485, (1 : Int)), (488, (1 : Int)), (489, (1 : Int)), (493, (1 : Int)), (504, (1 : Int)), (516, (1 : Int)), (517, (1 : Int)), (518, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (532, (1 : Int)), (534, (1 : Int)), (536, (1 : Int)), (549, (1 : Int)), (552, (1 : Int)), (553, (1 : Int)), (557, (1 : Int)), (568, (1 : Int)), (580, (1 : Int)), (581, (1 : Int)), (582, (1 : Int)), (584, (1 : Int)), (585, (1 : Int)), (588, (1 : Int)), (589, (1 : Int)), (590, (1 : Int)), (596, (1 : Int)), (598, (1 : Int)), (600, (1 : Int)), (621, (1 : Int)), (646, (1 : Int)), (652, (1 : Int)), (653, (1 : Int)), (654, (1 : Int)), (662, (1 : Int)), (685, (1 : Int)), (710, (1 : Int)), (716, (1 : Int)), (717, (1 : Int)), (718, (1 : Int)), (726, (1 : Int)), (741, (1 : Int)), (744, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (760, (1 : Int)), (772, (1 : Int)), (773, (1 : Int)), (774, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (788, (1 : Int)), (790, (1 : Int)), (792, (1 : Int)), (805, (1 : Int)), (808, (1 : Int)), (809, (1 : Int)), (813, (1 : Int)), (824, (1 : Int)), (836, (1 : Int)), (837, (1 : Int)), (838, (1 : Int)), (840, (1 : Int)), (841, (1 : Int)), (844, (1 : Int)), (845, (1 : Int)), (846, (1 : Int)), (852, (1 : Int)), (854, (1 : Int)), (856, (1 : Int)), (877, (1 : Int)), (902, (1 : Int)), (908, (1 : Int)), (909, (1 : Int)), (910, (1 : Int)), (918, (1 : Int)), (941, (1 : Int)), (966, (1 : Int)), (972, (1 : Int)), (973, (1 : Int)), (974, (1 : Int)), (982, (1 : Int)), (997, (1 : Int)), (1000, (1 : Int)), (1001, (1 : Int)), (1005, (1 : Int)), (1016, (1 : Int)), (1028, (1 : Int)), (1029, (1 : Int)), (1030, (1 : Int)), (1032, (1 : Int)), (1033, (1 : Int)), (1036, (1 : Int)), (1037, (1 : Int)), (1038, (1 : Int)), (1044, (1 : Int)), (1046, (1 : Int)), (1048, (1 : Int)), (1061, (1 : Int)), (1064, (1 : Int)), (1065, (1 : Int)), (1069, (1 : Int)), (1080, (1 : Int)), (1092, (1 : Int)), (1093, (1 : Int)), (1094, (1 : Int)), (1096, (1 : Int)), (1100, (1 : Int)), (1108, (1 : Int))], none, some (153 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part15_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part15, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part15,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 2, 0, 2, 1, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part16 : List Erdos1011Row := [⟨[(1126, (1 : Int)), (1134, (1 : Int)), (1142, (1 : Int)), (1158, (1 : Int)), (1166, (1 : Int)), (1174, (1 : Int)), (1190, (1 : Int)), (1198, (1 : Int)), (1206, (1 : Int)), (1222, (1 : Int)), (1230, (1 : Int)), (1238, (1 : Int)), (1254, (1 : Int)), (1262, (1 : Int)), (1270, (1 : Int)), (1286, (1 : Int)), (1294, (1 : Int)), (1302, (1 : Int)), (1318, (1 : Int)), (1326, (1 : Int)), (1334, (1 : Int)), (1350, (1 : Int)), (1358, (1 : Int)), (1366, (1 : Int)), (1380, (1 : Int)), (1381, (1 : Int)), (1382, (1 : Int)), (1384, (1 : Int)), (1385, (1 : Int)), (1388, (1 : Int)), (1389, (1 : Int)), (1390, (1 : Int)), (1396, (1 : Int)), (1398, (1 : Int)), (1400, (1 : Int)), (1412, (1 : Int)), (1413, (1 : Int)), (1414, (1 : Int)), (1416, (1 : Int)), (1417, (1 : Int)), (1420, (1 : Int)), (1421, (1 : Int)), (1422, (1 : Int)), (1428, (1 : Int)), (1430, (1 : Int)), (1432, (1 : Int)), (1444, (1 : Int)), (1445, (1 : Int)), (1446, (1 : Int)), (1448, (1 : Int)), (1449, (1 : Int)), (1452, (1 : Int)), (1453, (1 : Int)), (1454, (1 : Int)), (1460, (1 : Int)), (1462, (1 : Int)), (1464, (1 : Int)), (1476, (1 : Int)), (1477, (1 : Int)), (1478, (1 : Int)), (1480, (1 : Int)), (1481, (1 : Int)), (1484, (1 : Int)), (1485, (1 : Int)), (1486, (1 : Int)), (1492, (1 : Int)), (1494, (1 : Int)), (1496, (1 : Int)), (1508, (1 : Int)), (1509, (1 : Int)), (1510, (1 : Int)), (1512, (1 : Int)), (1513, (1 : Int)), (1516, (1 : Int)), (1517, (1 : Int)), (1518, (1 : Int)), (1524, (1 : Int)), (1526, (1 : Int)), (1528, (1 : Int)), (1540, (1 : Int)), (1541, (1 : Int)), (1542, (1 : Int)), (1544, (1 : Int)), (1545, (1 : Int)), (1548, (1 : Int)), (1549, (1 : Int)), (1550, (1 : Int)), (1556, (1 : Int)), (1558, (1 : Int)), (1560, (1 : Int)), (1572, (1 : Int)), (1573, (1 : Int)), (1574, (1 : Int)), (1576, (1 : Int)), (1577, (1 : Int)), (1580, (1 : Int)), (1581, (1 : Int)), (1582, (1 : Int)), (1588, (1 : Int)), (1590, (1 : Int)), (1592, (1 : Int)), (1604, (1 : Int)), (1605, (1 : Int)), (1606, (1 : Int)), (1608, (1 : Int)), (1609, (1 : Int)), (1612, (1 : Int)), (1613, (1 : Int)), (1614, (1 : Int)), (1620, (1 : Int)), (1622, (1 : Int)), (1624, (1 : Int)), (1636, (1 : Int)), (1637, (1 : Int)), (1638, (1 : Int)), (1640, (1 : Int)), (1641, (1 : Int)), (1644, (1 : Int)), (1645, (1 : Int)), (1646, (1 : Int)), (1652, (1 : Int)), (1654, (1 : Int)), (1656, (1 : Int)), (1668, (1 : Int)), (1669, (1 : Int)), (1670, (1 : Int)), (1672, (1 : Int)), (1673, (1 : Int)), (1676, (1 : Int)), (1677, (1 : Int)), (1678, (1 : Int)), (1684, (1 : Int)), (1686, (1 : Int)), (1688, (1 : Int)), (1700, (1 : Int)), (1701, (1 : Int)), (1702, (1 : Int)), (1704, (1 : Int)), (1705, (1 : Int)), (1708, (1 : Int)), (1709, (1 : Int)), (1710, (1 : Int)), (1716, (1 : Int)), (1718, (1 : Int)), (1720, (1 : Int)), (1732, (1 : Int)), (1733, (1 : Int)), (1734, (1 : Int)), (1736, (1 : Int)), (1737, (1 : Int)), (1740, (1 : Int)), (1741, (1 : Int)), (1742, (1 : Int)), (1748, (1 : Int)), (1750, (1 : Int)), (1752, (1 : Int)), (1764, (1 : Int)), (1765, (1 : Int)), (1766, (1 : Int)), (1768, (1 : Int)), (1769, (1 : Int)), (1772, (1 : Int)), (1773, (1 : Int)), (1774, (1 : Int)), (1780, (1 : Int)), (1782, (1 : Int)), (1784, (1 : Int)), (1796, (1 : Int)), (1797, (1 : Int)), (1798, (1 : Int)), (1800, (1 : Int)), (1801, (1 : Int)), (1804, (1 : Int)), (1805, (1 : Int)), (1806, (1 : Int)), (1812, (1 : Int)), (1814, (1 : Int)), (1816, (1 : Int)), (1828, (1 : Int)), (1829, (1 : Int)), (1830, (1 : Int)), (1832, (1 : Int)), (1833, (1 : Int)), (1836, (1 : Int)), (1837, (1 : Int)), (1838, (1 : Int)), (1844, (1 : Int)), (1846, (1 : Int)), (1848, (1 : Int)), (1860, (1 : Int)), (1861, (1 : Int)), (1862, (1 : Int)), (1864, (1 : Int)), (1865, (1 : Int)), (1868, (1 : Int)), (1869, (1 : Int)), (1870, (1 : Int)), (1876, (1 : Int)), (1878, (1 : Int)), (1880, (1 : Int)), (1892, (1 : Int)), (1893, (1 : Int)), (1894, (1 : Int)), (1896, (1 : Int)), (1897, (1 : Int)), (1900, (1 : Int)), (1901, (1 : Int)), (1902, (1 : Int)), (1908, (1 : Int)), (1910, (1 : Int)), (1912, (1 : Int)), (1924, (1 : Int)), (1925, (1 : Int)), (1926, (1 : Int)), (1928, (1 : Int)), (1929, (1 : Int)), (1932, (1 : Int)), (1933, (1 : Int)), (1934, (1 : Int)), (1940, (1 : Int)), (1942, (1 : Int)), (1944, (1 : Int)), (1956, (1 : Int)), (1957, (1 : Int)), (1958, (1 : Int)), (1960, (1 : Int)), (1961, (1 : Int)), (1964, (1 : Int)), (1965, (1 : Int)), (1966, (1 : Int)), (1972, (1 : Int)), (1974, (1 : Int)), (1976, (1 : Int)), (1988, (1 : Int)), (1989, (1 : Int)), (1990, (1 : Int)), (1992, (1 : Int)), (1993, (1 : Int)), (1996, (1 : Int)), (1997, (1 : Int)), (1998, (1 : Int)), (2004, (1 : Int)), (2006, (1 : Int)), (2008, (1 : Int)), (2020, (1 : Int)), (2021, (1 : Int)), (2022, (1 : Int)), (2024, (1 : Int)), (2025, (1 : Int)), (2028, (1 : Int)), (2029, (1 : Int)), (2030, (1 : Int)), (2036, (1 : Int)), (2038, (1 : Int)), (2040, (1 : Int)), (2052, (1 : Int)), (2053, (1 : Int)), (2054, (1 : Int)), (2056, (1 : Int)), (2057, (1 : Int)), (2060, (1 : Int)), (2061, (1 : Int)), (2062, (1 : Int)), (2068, (1 : Int)), (2070, (1 : Int)), (2072, (1 : Int)), (2084, (1 : Int)), (2085, (1 : Int)), (2086, (1 : Int)), (2088, (1 : Int)), (2089, (1 : Int)), (2092, (1 : Int)), (2093, (1 : Int)), (2094, (1 : Int)), (2100, (1 : Int)), (2102, (1 : Int)), (2104, (1 : Int)), (2116, (1 : Int)), (2117, (1 : Int)), (2118, (1 : Int)), (2120, (1 : Int)), (2124, (1 : Int)), (2132, (1 : Int))], none, some (3 : Int)⟩,
    ⟨[(1166, (1 : Int)), (142, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1174, (1 : Int)), (150, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1198, (1 : Int)), (174, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1206, (1 : Int)), (182, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1222, (1 : Int)), (198, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1230, (1 : Int)), (206, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1238, (1 : Int)), (214, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1286, (1 : Int)), (262, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1294, (1 : Int)), (270, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1302, (1 : Int)), (278, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1318, (1 : Int)), (294, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1326, (1 : Int)), (302, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1334, (1 : Int)), (310, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1350, (1 : Int)), (326, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1358, (1 : Int)), (334, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1366, (1 : Int)), (342, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1414, (1 : Int)), (390, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1421, (1 : Int)), (397, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1422, (1 : Int)), (398, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1430, (1 : Int)), (406, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1446, (1 : Int)), (422, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1453, (1 : Int)), (429, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1454, (1 : Int)), (430, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part16_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part16 = erdos1011LPSelectRows (coverPreRows 10 5 253 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 253)) [0, 5, 6, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 38, 42, 43, 45, 49, 53, 54] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part16_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part16, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part16_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part17 : List Erdos1011Row := [⟨[(1460, (1 : Int)), (436, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1462, (1 : Int)), (438, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1464, (1 : Int)), (440, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1478, (1 : Int)), (454, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1484, (1 : Int)), (460, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1485, (1 : Int)), (461, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1486, (1 : Int)), (462, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1492, (1 : Int)), (468, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1494, (1 : Int)), (470, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1496, (1 : Int)), (472, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1513, (1 : Int)), (489, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1528, (1 : Int)), (504, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1541, (1 : Int)), (517, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1542, (1 : Int)), (518, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1545, (1 : Int)), (521, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1549, (1 : Int)), (525, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1556, (1 : Int)), (532, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1558, (1 : Int)), (534, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1560, (1 : Int)), (536, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1573, (1 : Int)), (549, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1574, (1 : Int)), (550, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1576, (1 : Int)), (552, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1577, (1 : Int)), (553, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part17_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part17 = erdos1011LPSelectRows (coverPreRows 10 5 253 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 253)) [55, 56, 57, 60, 63, 64, 65, 66, 67, 68, 73, 79, 81, 82, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part17_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part17, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part17_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part18 : List Erdos1011Row := [⟨[(1581, (1 : Int)), (557, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1588, (1 : Int)), (564, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1592, (1 : Int)), (568, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1604, (1 : Int)), (580, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1605, (1 : Int)), (581, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1606, (1 : Int)), (582, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1608, (1 : Int)), (584, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1609, (1 : Int)), (585, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1612, (1 : Int)), (588, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1613, (1 : Int)), (589, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1614, (1 : Int)), (590, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1620, (1 : Int)), (596, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1622, (1 : Int)), (598, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1624, (1 : Int)), (600, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1670, (1 : Int)), (646, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1702, (1 : Int)), (678, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1709, (1 : Int)), (685, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1716, (1 : Int)), (692, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part18_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part18 = erdos1011LPSelectRows (coverPreRows 10 5 253 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 253)) [97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 126, 130, 131, 133, 137, 141, 142, 143] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part18_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part18, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part18_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part19 : List Erdos1011Row := [⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1734, (1 : Int)), (710, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1740, (1 : Int)), (716, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1748, (1 : Int)), (724, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1769, (1 : Int)), (745, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1784, (1 : Int)), (760, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1797, (1 : Int)), (773, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1798, (1 : Int)), (774, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1801, (1 : Int)), (777, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1812, (1 : Int)), (788, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1814, (1 : Int)), (790, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1816, (1 : Int)), (792, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1829, (1 : Int)), (805, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1830, (1 : Int)), (806, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1832, (1 : Int)), (808, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1833, (1 : Int)), (809, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1837, (1 : Int)), (813, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part19_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part19 = erdos1011LPSelectRows (coverPreRows 10 5 253 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 253)) [144, 145, 148, 151, 152, 153, 154, 155, 156, 161, 167, 169, 170, 172, 174, 175, 176, 177, 178, 180, 181, 182, 183, 185] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part19_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part19, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part19_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part20 : List Erdos1011Row := [⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1844, (1 : Int)), (820, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1848, (1 : Int)), (824, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1860, (1 : Int)), (836, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1861, (1 : Int)), (837, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1862, (1 : Int)), (838, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1864, (1 : Int)), (840, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1865, (1 : Int)), (841, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1868, (1 : Int)), (844, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1869, (1 : Int)), (845, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1870, (1 : Int)), (846, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1876, (1 : Int)), (852, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1878, (1 : Int)), (854, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1880, (1 : Int)), (856, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1926, (1 : Int)), (902, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1965, (1 : Int)), (941, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part20_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part20 = erdos1011LPSelectRows (coverPreRows 10 5 253 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 253)) [186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 214, 218, 219, 221, 225, 229, 230, 231, 232] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part20_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part20, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part20_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part21 : List Erdos1011Row := [⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1990, (1 : Int)), (966, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1996, (1 : Int)), (972, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1997, (1 : Int)), (973, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1998, (1 : Int)), (974, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2006, (1 : Int)), (982, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2008, (1 : Int)), (984, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2054, (1 : Int)), (1030, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2057, (1 : Int)), (1033, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2061, (1 : Int)), (1037, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2062, (1 : Int)), (1038, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2068, (1 : Int)), (1044, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2070, (1 : Int)), (1046, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2072, (1 : Int)), (1048, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2085, (1 : Int)), (1061, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2086, (1 : Int)), (1062, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2088, (1 : Int)), (1064, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2089, (1 : Int)), (1065, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2093, (1 : Int)), (1069, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2094, (1 : Int)), (1070, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part21_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part21 = erdos1011LPSelectRows (coverPreRows 10 5 253 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 253)) [233, 236, 239, 240, 241, 242, 243, 244, 249, 255, 257, 258, 260, 262, 263, 264, 265, 266, 268, 269, 270, 271, 273, 274] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part21_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part21, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part21_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part22 : List Erdos1011Row := [⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2102, (1 : Int)), (1078, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2104, (1 : Int)), (1080, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2116, (1 : Int)), (1092, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2117, (1 : Int)), (1093, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2118, (1 : Int)), (1094, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2120, (1 : Int)), (1096, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2124, (1 : Int)), (1100, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2132, (1 : Int)), (1108, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1126, (-1 : Int)), (1134, (-1 : Int)), (1142, (-1 : Int)), (1158, (-1 : Int)), (1166, (-1 : Int)), (1174, (-1 : Int)), (1190, (-1 : Int)), (1198, (-1 : Int)), (1206, (-1 : Int)), (1222, (-1 : Int)), (1230, (-1 : Int)), (1238, (-1 : Int)), (1254, (-1 : Int)), (1262, (-1 : Int)), (1270, (-1 : Int)), (1286, (-1 : Int)), (1294, (-1 : Int)), (1302, (-1 : Int)), (1318, (-1 : Int)), (1326, (-1 : Int)), (1334, (-1 : Int)), (1350, (-1 : Int)), (1358, (-1 : Int)), (1366, (-1 : Int)), (1382, (-1 : Int)), (1390, (-1 : Int)), (1398, (-1 : Int)), (1414, (-1 : Int)), (1422, (-1 : Int)), (1430, (-1 : Int)), (1446, (-1 : Int)), (1454, (-1 : Int)), (1462, (-1 : Int)), (1478, (-1 : Int)), (1486, (-1 : Int)), (1494, (-1 : Int)), (1510, (-1 : Int)), (1518, (-1 : Int)), (1526, (-1 : Int)), (1542, (-1 : Int)), (1550, (-1 : Int)), (1558, (-1 : Int)), (1574, (-1 : Int)), (1582, (-1 : Int)), (1590, (-1 : Int)), (1606, (-1 : Int)), (1614, (-1 : Int)), (1622, (-1 : Int)), (1638, (-1 : Int)), (1646, (-1 : Int)), (1654, (-1 : Int)), (1670, (-1 : Int)), (1678, (-1 : Int)), (1686, (-1 : Int)), (1702, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1734, (-1 : Int)), (1742, (-1 : Int)), (1750, (-1 : Int)), (1766, (-1 : Int)), (1774, (-1 : Int)), (1782, (-1 : Int)), (1798, (-1 : Int)), (1806, (-1 : Int)), (1814, (-1 : Int)), (1830, (-1 : Int)), (1838, (-1 : Int)), (1846, (-1 : Int)), (1862, (-1 : Int)), (1870, (-1 : Int)), (1878, (-1 : Int)), (1894, (-1 : Int)), (1902, (-1 : Int)), (1910, (-1 : Int)), (1926, (-1 : Int)), (1934, (-1 : Int)), (1942, (-1 : Int)), (1958, (-1 : Int)), (1966, (-1 : Int)), (1974, (-1 : Int)), (1990, (-1 : Int)), (1998, (-1 : Int)), (2006, (-1 : Int)), (2022, (-1 : Int)), (2030, (-1 : Int)), (2038, (-1 : Int)), (2054, (-1 : Int)), (2062, (-1 : Int)), (2070, (-1 : Int)), (2086, (-1 : Int)), (2094, (-1 : Int)), (2102, (-1 : Int)), (2118, (-1 : Int))], none, some (-1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part22_eq : erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part22 = erdos1011LPSelectRows (coverPreRows 10 5 253 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 253)) [275, 276, 277, 278, 279, 280, 281, 282, 283, 284] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part22_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part22, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part22_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part23 : List Erdos1011Row := [⟨[(1174, (-1 : Int)), (1206, (-1 : Int)), (1238, (-1 : Int)), (1302, (-1 : Int)), (1334, (-1 : Int)), (1366, (-1 : Int)), (1400, (-1 : Int)), (1428, (-1 : Int)), (1430, (-1 : Int)), (1432, (-1 : Int)), (1460, (-1 : Int)), (1462, (-1 : Int)), (1464, (-1 : Int)), (1492, (-1 : Int)), (1494, (-1 : Int)), (1496, (-1 : Int)), (1528, (-1 : Int)), (1556, (-1 : Int)), (1558, (-1 : Int)), (1560, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1620, (-1 : Int)), (1622, (-1 : Int)), (1624, (-1 : Int)), (1656, (-1 : Int)), (1684, (-1 : Int)), (1686, (-1 : Int)), (1688, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1748, (-1 : Int)), (1750, (-1 : Int)), (1752, (-1 : Int)), (1784, (-1 : Int)), (1812, (-1 : Int)), (1814, (-1 : Int)), (1816, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1876, (-1 : Int)), (1878, (-1 : Int)), (1880, (-1 : Int)), (1912, (-1 : Int)), (1940, (-1 : Int)), (1942, (-1 : Int)), (1944, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2004, (-1 : Int)), (2006, (-1 : Int)), (2008, (-1 : Int)), (2040, (-1 : Int)), (2068, (-1 : Int)), (2070, (-1 : Int)), (2072, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2132, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (56, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (248, (1 : Int)), (276, (1 : Int)), (280, (1 : Int)), (308, (1 : Int)), (312, (1 : Int)), (340, (1 : Int)), (344, (1 : Int))], none, some (6 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part23_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part23, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part23,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 2)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 1, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part24 : List Erdos1011Row := [⟨[(1174, (-1 : Int)), (1206, (-1 : Int)), (1238, (-1 : Int)), (1302, (-1 : Int)), (1334, (-1 : Int)), (1366, (-1 : Int)), (1389, (-1 : Int)), (1414, (-1 : Int)), (1420, (-1 : Int)), (1421, (-1 : Int)), (1422, (-1 : Int)), (1430, (-1 : Int)), (1446, (-1 : Int)), (1452, (-1 : Int)), (1453, (-1 : Int)), (1454, (-1 : Int)), (1462, (-1 : Int)), (1478, (-1 : Int)), (1484, (-1 : Int)), (1485, (-1 : Int)), (1486, (-1 : Int)), (1494, (-1 : Int)), (1509, (-1 : Int)), (1512, (-1 : Int)), (1513, (-1 : Int)), (1517, (-1 : Int)), (1528, (-1 : Int)), (1540, (-1 : Int)), (1541, (-1 : Int)), (1542, (-1 : Int)), (1544, (-1 : Int)), (1545, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1556, (-1 : Int)), (1558, (-1 : Int)), (1560, (-1 : Int)), (1572, (-1 : Int)), (1573, (-1 : Int)), (1574, (-1 : Int)), (1576, (-1 : Int)), (1577, (-1 : Int)), (1580, (-1 : Int)), (1581, (-1 : Int)), (1582, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1604, (-1 : Int)), (1605, (-1 : Int)), (1606, (-1 : Int)), (1608, (-1 : Int)), (1609, (-1 : Int)), (1612, (-1 : Int)), (1613, (-1 : Int)), (1614, (-1 : Int)), (1620, (-1 : Int)), (1622, (-1 : Int)), (1624, (-1 : Int)), (1645, (-1 : Int)), (1670, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1686, (-1 : Int)), (1702, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1734, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1750, (-1 : Int)), (1765, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1784, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1812, (-1 : Int)), (1814, (-1 : Int)), (1816, (-1 : Int)), (1828, (-1 : Int)), (1829, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1833, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1860, (-1 : Int)), (1861, (-1 : Int)), (1862, (-1 : Int)), (1864, (-1 : Int)), (1865, (-1 : Int)), (1868, (-1 : Int)), (1869, (-1 : Int)), (1870, (-1 : Int)), (1876, (-1 : Int)), (1878, (-1 : Int)), (1880, (-1 : Int)), (1901, (-1 : Int)), (1926, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1942, (-1 : Int)), (1958, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1974, (-1 : Int)), (1990, (-1 : Int)), (1996, (-1 : Int)), (1997, (-1 : Int)), (1998, (-1 : Int)), (2006, (-1 : Int)), (2021, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2040, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2068, (-1 : Int)), (2070, (-1 : Int)), (2072, (-1 : Int)), (2084, (-1 : Int)), (2085, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2089, (-1 : Int)), (2092, (-1 : Int)), (2093, (-1 : Int)), (2094, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2116, (-1 : Int)), (2117, (-1 : Int)), (2118, (-1 : Int)), (2120, (-1 : Int)), (2124, (-1 : Int)), (2132, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (37, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (89, (-1 : Int)), (248, (1 : Int)), (276, (1 : Int)), (280, (1 : Int)), (308, (1 : Int)), (312, (1 : Int)), (340, (1 : Int)), (344, (1 : Int))], none, some (6 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part24_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part24, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part24,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 2)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 1, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part25 : List Erdos1011Row := [⟨[(1166, (-1 : Int)), (1198, (-1 : Int)), (1230, (-1 : Int)), (1286, (-1 : Int)), (1294, (-1 : Int)), (1302, (-1 : Int)), (1318, (-1 : Int)), (1326, (-1 : Int)), (1334, (-1 : Int)), (1350, (-1 : Int)), (1358, (-1 : Int)), (1366, (-1 : Int)), (1389, (-1 : Int)), (1420, (-1 : Int)), (1421, (-1 : Int)), (1422, (-1 : Int)), (1452, (-1 : Int)), (1453, (-1 : Int)), (1454, (-1 : Int)), (1484, (-1 : Int)), (1485, (-1 : Int)), (1486, (-1 : Int)), (1509, (-1 : Int)), (1512, (-1 : Int)), (1513, (-1 : Int)), (1517, (-1 : Int)), (1528, (-1 : Int)), (1540, (-1 : Int)), (1541, (-1 : Int)), (1542, (-1 : Int)), (1544, (-1 : Int)), (1545, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1556, (-1 : Int)), (1558, (-1 : Int)), (1560, (-1 : Int)), (1572, (-1 : Int)), (1573, (-1 : Int)), (1574, (-1 : Int)), (1576, (-1 : Int)), (1577, (-1 : Int)), (1580, (-1 : Int)), (1581, (-1 : Int)), (1582, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1604, (-1 : Int)), (1605, (-1 : Int)), (1606, (-1 : Int)), (1608, (-1 : Int)), (1609, (-1 : Int)), (1612, (-1 : Int)), (1613, (-1 : Int)), (1614, (-1 : Int)), (1620, (-1 : Int)), (1622, (-1 : Int)), (1624, (-1 : Int)), (1645, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1765, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1784, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1812, (-1 : Int)), (1814, (-1 : Int)), (1816, (-1 : Int)), (1828, (-1 : Int)), (1829, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1833, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1860, (-1 : Int)), (1861, (-1 : Int)), (1862, (-1 : Int)), (1864, (-1 : Int)), (1865, (-1 : Int)), (1868, (-1 : Int)), (1869, (-1 : Int)), (1870, (-1 : Int)), (1876, (-1 : Int)), (1878, (-1 : Int)), (1880, (-1 : Int)), (1901, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1996, (-1 : Int)), (1997, (-1 : Int)), (1998, (-1 : Int)), (2021, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2040, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2068, (-1 : Int)), (2070, (-1 : Int)), (2072, (-1 : Int)), (2084, (-1 : Int)), (2085, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2089, (-1 : Int)), (2092, (-1 : Int)), (2093, (-1 : Int)), (2094, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2116, (-1 : Int)), (2117, (-1 : Int)), (2118, (-1 : Int)), (2120, (-1 : Int)), (2124, (-1 : Int)), (2132, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (37, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (89, (-1 : Int)), (248, (1 : Int)), (276, (1 : Int)), (280, (1 : Int)), (308, (1 : Int)), (312, (1 : Int)), (340, (1 : Int)), (344, (1 : Int))], none, some (6 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part25_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part25, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part25,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 2)
  apply cover_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 2, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part26 : List Erdos1011Row := [⟨[(1206, (-1 : Int)), (1222, (-1 : Int)), (1230, (-1 : Int)), (1238, (-1 : Int)), (1334, (-1 : Int)), (1350, (-1 : Int)), (1358, (-1 : Int)), (1366, (-1 : Int)), (1385, (-1 : Int)), (1413, (-1 : Int)), (1417, (-1 : Int)), (1421, (-1 : Int)), (1448, (-1 : Int)), (1449, (-1 : Int)), (1460, (-1 : Int)), (1462, (-1 : Int)), (1464, (-1 : Int)), (1476, (-1 : Int)), (1477, (-1 : Int)), (1478, (-1 : Int)), (1480, (-1 : Int)), (1481, (-1 : Int)), (1484, (-1 : Int)), (1485, (-1 : Int)), (1486, (-1 : Int)), (1492, (-1 : Int)), (1494, (-1 : Int)), (1496, (-1 : Int)), (1513, (-1 : Int)), (1541, (-1 : Int)), (1545, (-1 : Int)), (1549, (-1 : Int)), (1576, (-1 : Int)), (1577, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1604, (-1 : Int)), (1605, (-1 : Int)), (1606, (-1 : Int)), (1608, (-1 : Int)), (1609, (-1 : Int)), (1612, (-1 : Int)), (1613, (-1 : Int)), (1614, (-1 : Int)), (1620, (-1 : Int)), (1622, (-1 : Int)), (1624, (-1 : Int)), (1641, (-1 : Int)), (1669, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1704, (-1 : Int)), (1705, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1732, (-1 : Int)), (1733, (-1 : Int)), (1734, (-1 : Int)), (1736, (-1 : Int)), (1737, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1748, (-1 : Int)), (1750, (-1 : Int)), (1752, (-1 : Int)), (1769, (-1 : Int)), (1797, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1832, (-1 : Int)), (1833, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1860, (-1 : Int)), (1861, (-1 : Int)), (1862, (-1 : Int)), (1864, (-1 : Int)), (1865, (-1 : Int)), (1868, (-1 : Int)), (1869, (-1 : Int)), (1870, (-1 : Int)), (1876, (-1 : Int)), (1878, (-1 : Int)), (1880, (-1 : Int)), (1897, (-1 : Int)), (1925, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (1960, (-1 : Int)), (1961, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (1988, (-1 : Int)), (1989, (-1 : Int)), (1990, (-1 : Int)), (1992, (-1 : Int)), (1993, (-1 : Int)), (1996, (-1 : Int)), (1997, (-1 : Int)), (1998, (-1 : Int)), (2004, (-1 : Int)), (2006, (-1 : Int)), (2008, (-1 : Int)), (2025, (-1 : Int)), (2053, (-1 : Int)), (2057, (-1 : Int)), (2061, (-1 : Int)), (2088, (-1 : Int)), (2089, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2116, (-1 : Int)), (2117, (-1 : Int)), (2118, (-1 : Int)), (2120, (-1 : Int)), (2124, (-1 : Int)), (2132, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (25, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (45, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (141, (1 : Int)), (204, (1 : Int)), (205, (1 : Int)), (233, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (296, (1 : Int)), (297, (1 : Int)), (308, (1 : Int)), (312, (1 : Int)), (324, (1 : Int)), (325, (1 : Int)), (328, (1 : Int)), (329, (1 : Int)), (332, (1 : Int)), (333, (1 : Int)), (340, (1 : Int)), (344, (1 : Int))], none, some (18 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part26_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part26, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part26,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 2)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 2, 0, 1, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part27 : List Erdos1011Row := [⟨[(1385, (-1 : Int)), (1413, (-1 : Int)), (1417, (-1 : Int)), (1421, (-1 : Int)), (1445, (-1 : Int)), (1449, (-1 : Int)), (1453, (-1 : Int)), (1477, (-1 : Int)), (1481, (-1 : Int)), (1485, (-1 : Int)), (1513, (-1 : Int)), (1541, (-1 : Int)), (1545, (-1 : Int)), (1549, (-1 : Int)), (1573, (-1 : Int)), (1577, (-1 : Int)), (1581, (-1 : Int)), (1605, (-1 : Int)), (1609, (-1 : Int)), (1613, (-1 : Int)), (1641, (-1 : Int)), (1669, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1701, (-1 : Int)), (1705, (-1 : Int)), (1709, (-1 : Int)), (1733, (-1 : Int)), (1737, (-1 : Int)), (1741, (-1 : Int)), (1769, (-1 : Int)), (1797, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1829, (-1 : Int)), (1833, (-1 : Int)), (1837, (-1 : Int)), (1861, (-1 : Int)), (1865, (-1 : Int)), (1869, (-1 : Int)), (1897, (-1 : Int)), (1925, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (1957, (-1 : Int)), (1961, (-1 : Int)), (1965, (-1 : Int)), (1989, (-1 : Int)), (1993, (-1 : Int)), (1997, (-1 : Int)), (2025, (-1 : Int)), (2053, (-1 : Int)), (2057, (-1 : Int)), (2061, (-1 : Int)), (2085, (-1 : Int)), (2089, (-1 : Int)), (2093, (-1 : Int)), (2117, (-1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (56, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (141, (1 : Int)), (173, (1 : Int)), (205, (1 : Int)), (233, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (293, (1 : Int)), (297, (1 : Int)), (301, (1 : Int)), (325, (1 : Int)), (329, (1 : Int)), (333, (1 : Int))], none, some (12 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part27_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part27, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part27,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 2)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 2, 2, 1, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part23 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part24 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part25 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part26 ++ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part27)))))))))))))))))))))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part1 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part2 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part3 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part4 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part5 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part6 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part7 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part8 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part9 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part10 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part11 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part12 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part13 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part14 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part15 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part16 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part17 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part18 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part19 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part20 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part21 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part22 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part23 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part24 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part25 ++ (erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part26 ++ erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part27))))))))))))))))))))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part8_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part9_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part10_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part11_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part12_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part13_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part14_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part15_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part16_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part17_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part18_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part19_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part20_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part21_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part22_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part23_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part24_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part25_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part26_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_part27_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t4_sparse5_subset
end ProofLab.Erdos1011N41
