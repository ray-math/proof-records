import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part0_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part0 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [0, 36, 64, 121, 122, 123, 124, 125, 126, 127, 128, 129] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part0, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part1 : List Erdos1011Row := [⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part1_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part1 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [130, 162, 170, 171, 193, 201, 202, 237, 252, 279, 289, 325] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part1, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part2 : List Erdos1011Row := [⟨[(14, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part2_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part2 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [340, 341, 382, 397, 398, 458, 483, 518, 528, 564, 579, 580] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part2, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part3 : List Erdos1011Row := [⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part3_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part3 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [618, 636, 637, 698, 722, 724, 751, 766, 769, 783, 784, 787] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part3, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part0_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part1_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part2_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse48_part3_sub
end ProofLab.Erdos1011N41
