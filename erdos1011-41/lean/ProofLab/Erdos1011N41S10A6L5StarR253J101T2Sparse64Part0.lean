import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (152, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (184, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part0_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [0, 36, 64, 182, 186, 213, 217, 264, 273, 289, 304, 311] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part1 : List Erdos1011Row := [⟨[(57, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part1_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [319, 326, 330, 332, 334, 344, 346, 348, 355, 359, 360, 362] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part2 : List Erdos1011Row := [⟨[(7, (1 : Int)), (293, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (296, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part2_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [367, 376, 380, 387, 389, 397, 403, 405, 410, 416, 417, 429] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part3 : List Erdos1011Row := [⟨[(67, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (328, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part3_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [430, 441, 452, 461, 462, 467, 477, 483, 487, 491, 497, 509] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part3, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part0_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part1_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part2_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse64_part3_sub
end ProofLab.Erdos1011N41
