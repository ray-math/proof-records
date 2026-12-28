import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (16, (1 : Int)), (46, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(15, (1 : Int)), (17, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(38, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(39, (1 : Int)), (49, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part0_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [0, 1, 5, 36, 50, 55, 64, 67, 85, 86, 88, 89] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part1 : List Erdos1011Row := [⟨[(35, (1 : Int)), (37, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(57, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (89, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (204, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part1_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [91, 129, 131, 132, 172, 203, 241, 247, 284, 289, 304, 305] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part2 : List Erdos1011Row := [⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (293, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part2_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [311, 326, 330, 337, 348, 355, 362, 367, 380, 385, 389, 392] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part3 : List Erdos1011Row := [⟨[(47, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part3_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [404, 416, 429, 454, 461, 472, 490, 501, 512, 533, 534, 538] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part3, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part0_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part1_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part2_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse5_part3_sub
end ProofLab.Erdos1011N41
