import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (8, (1 : Int)), (38, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(14, (1 : Int)), (16, (1 : Int)), (46, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part0_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part0 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [0, 3, 6, 15, 19, 36, 39, 49, 50, 64, 85, 86] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part0, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part1 : List Erdos1011Row := [⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part1_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part1 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 160, 170] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part1, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part2 : List Erdos1011Row := [⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part2_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part2 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [171, 191, 193, 202, 237, 238, 253, 513, 539, 552, 563, 580] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part2, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part3 : List Erdos1011Row := [⟨[(8, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part3_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part3 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [596, 609, 620, 636, 656, 678, 696, 723, 750, 752, 760, 765] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part3, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part0_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part1_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part2_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse37_part3_sub
end ProofLab.Erdos1011N41
