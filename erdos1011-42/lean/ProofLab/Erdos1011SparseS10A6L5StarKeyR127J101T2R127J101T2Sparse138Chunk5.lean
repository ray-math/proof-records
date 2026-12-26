import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse138_chunk5 : List Erdos1011Row :=
  [⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (237, (1 : Int)), (262, (1 : Int)), (268, (1 : Int)), (269, (1 : Int)), (270, (1 : Int)), (278, (1 : Int)), (294, (1 : Int)), (300, (1 : Int)), (301, (1 : Int)), (302, (1 : Int)), (310, (1 : Int)), (326, (1 : Int)), (332, (1 : Int)), (333, (1 : Int)), (334, (1 : Int)), (342, (1 : Int)), (365, (1 : Int)), (390, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (406, (1 : Int)), (422, (1 : Int)), (428, (1 : Int)), (429, (1 : Int)), (430, (1 : Int)), (438, (1 : Int)), (454, (1 : Int)), (460, (1 : Int)), (461, (1 : Int)), (462, (1 : Int)), (470, (1 : Int)), (493, (1 : Int)), (518, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (534, (1 : Int)), (550, (1 : Int)), (556, (1 : Int)), (557, (1 : Int)), (558, (1 : Int)), (566, (1 : Int)), (582, (1 : Int)), (588, (1 : Int)), (589, (1 : Int)), (590, (1 : Int)), (598, (1 : Int)), (621, (1 : Int)), (646, (1 : Int)), (652, (1 : Int)), (653, (1 : Int)), (654, (1 : Int)), (662, (1 : Int)), (678, (1 : Int)), (684, (1 : Int)), (685, (1 : Int)), (686, (1 : Int)), (694, (1 : Int)), (710, (1 : Int)), (716, (1 : Int)), (717, (1 : Int)), (718, (1 : Int)), (726, (1 : Int)), (749, (1 : Int)), (774, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (790, (1 : Int)), (806, (1 : Int)), (812, (1 : Int)), (813, (1 : Int)), (814, (1 : Int)), (822, (1 : Int)), (838, (1 : Int)), (844, (1 : Int)), (845, (1 : Int)), (846, (1 : Int)), (854, (1 : Int)), (877, (1 : Int)), (902, (1 : Int)), (908, (1 : Int)), (909, (1 : Int)), (910, (1 : Int)), (918, (1 : Int)), (934, (1 : Int)), (940, (1 : Int)), (941, (1 : Int)), (942, (1 : Int)), (950, (1 : Int)), (966, (1 : Int)), (972, (1 : Int)), (973, (1 : Int)), (974, (1 : Int)), (982, (1 : Int)), (1005, (1 : Int)), (1030, (1 : Int)), (1036, (1 : Int)), (1037, (1 : Int)), (1038, (1 : Int)), (1046, (1 : Int)), (1062, (1 : Int)), (1068, (1 : Int)), (1069, (1 : Int)), (1070, (1 : Int)), (1078, (1 : Int)), (1094, (1 : Int)), (1100, (1 : Int))], none, some (111 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse138_chunk5_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse138_chunk5 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [2854, 2855, 2856, 2857, 2858, 2859, 2886] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse138_chunk5_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse138_chunk5) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse138_chunk5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
