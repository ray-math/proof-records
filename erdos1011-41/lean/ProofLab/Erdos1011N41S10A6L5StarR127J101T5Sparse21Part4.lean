import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part16 : List Erdos1011Row := [⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part16_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part16 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2856, 2857, 2858, 2859] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part16_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part16, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part16_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part17 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (13, (-1 : Int)), (25, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (173, (1 : Int)), (198, (1 : Int)), (204, (1 : Int)), (205, (1 : Int)), (206, (1 : Int)), (214, (1 : Int)), (237, (1 : Int)), (262, (1 : Int)), (268, (1 : Int)), (269, (1 : Int)), (270, (1 : Int)), (278, (1 : Int)), (301, (1 : Int)), (326, (1 : Int)), (332, (1 : Int)), (333, (1 : Int)), (334, (1 : Int)), (342, (1 : Int)), (365, (1 : Int)), (390, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (406, (1 : Int)), (429, (1 : Int)), (454, (1 : Int)), (460, (1 : Int)), (461, (1 : Int)), (462, (1 : Int)), (470, (1 : Int)), (493, (1 : Int)), (518, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (534, (1 : Int)), (557, (1 : Int)), (582, (1 : Int)), (588, (1 : Int)), (589, (1 : Int)), (590, (1 : Int)), (598, (1 : Int)), (621, (1 : Int)), (646, (1 : Int)), (652, (1 : Int)), (653, (1 : Int)), (654, (1 : Int)), (662, (1 : Int)), (685, (1 : Int)), (710, (1 : Int)), (716, (1 : Int)), (717, (1 : Int)), (718, (1 : Int)), (726, (1 : Int)), (749, (1 : Int)), (774, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (790, (1 : Int)), (813, (1 : Int)), (838, (1 : Int)), (844, (1 : Int)), (845, (1 : Int)), (846, (1 : Int)), (854, (1 : Int)), (877, (1 : Int)), (902, (1 : Int)), (908, (1 : Int)), (909, (1 : Int)), (910, (1 : Int)), (918, (1 : Int)), (941, (1 : Int)), (966, (1 : Int)), (972, (1 : Int)), (973, (1 : Int)), (974, (1 : Int)), (982, (1 : Int)), (1005, (1 : Int)), (1030, (1 : Int)), (1036, (1 : Int)), (1037, (1 : Int)), (1038, (1 : Int)), (1046, (1 : Int)), (1069, (1 : Int)), (1094, (1 : Int)), (1100, (1 : Int))], none, some (87 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part17_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part17, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part17,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 2, 0, 2, 2, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part18 : List Erdos1011Row := [⟨[(1292, (1 : Int)), (268, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1449, (1 : Int)), (425, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part18_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part18 = erdos1011LPSelectRows (coverPreRows 10 5 127 5 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [17, 71] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part18_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part18, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part18_eq] at hr
  apply cover_into_rows (k := 3)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part16_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part17_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse21_part18_sub
end ProofLab.Erdos1011N41
