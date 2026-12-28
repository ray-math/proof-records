import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (152, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (212, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part0_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [0, 36, 64, 186, 258, 272, 284, 289, 304, 310, 318, 319] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part1 : List Erdos1011Row := [⟨[(7, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (296, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (324, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part1_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [323, 330, 332, 346, 359, 376, 380, 385, 389, 405, 416, 423] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part2 : List Erdos1011Row := [⟨[(7, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (328, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part2_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [427, 441, 449, 458, 467, 486, 491, 512, 513, 534, 538, 592] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part3 : List Erdos1011Row := [⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part3_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [647, 734, 762, 890, 963, 978, 1088, 1111, 1160, 1164, 1178, 1193] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part3, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part0_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part1_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part2_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse68_part3_sub
end ProofLab.Erdos1011N41
