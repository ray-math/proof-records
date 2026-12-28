import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(14, (1 : Int)), (16, (1 : Int)), (46, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part0_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part0 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [0, 4, 8, 36, 49, 50, 64, 85, 86, 121, 122, 123] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part0, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part1 : List Erdos1011Row := [⟨[(59, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part1_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part1 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [124, 125, 126, 127, 128, 129, 130, 160, 165, 171, 191, 196] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part1, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part2 : List Erdos1011Row := [⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part2_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part2 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [202, 234, 243, 254, 330, 341, 387, 398, 467, 485, 569, 580] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part2, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part3 : List Erdos1011Row := [⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part3_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part3 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [626, 637, 706, 724, 750, 765, 783, 856, 874, 950, 968, 1074] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part3, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part0_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part1_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part2_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse41_part3_sub
end ProofLab.Erdos1011N41
