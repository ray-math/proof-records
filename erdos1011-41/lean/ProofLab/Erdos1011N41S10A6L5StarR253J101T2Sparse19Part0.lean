import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part0_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [0, 5, 15, 18, 36, 64, 67, 85, 86, 87, 129, 135] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part1 : List Erdos1011Row := [⟨[(59, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (78, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int)), (184, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (212, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part1_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [136, 137, 217, 238, 259, 273, 304, 347, 362, 403, 417, 487] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part2 : List Erdos1011Row := [⟨[(46, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part2_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [509, 533, 539, 540, 565, 619, 666, 671, 682, 688, 691, 693] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part3 : List Erdos1011Row := [⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(632, (1 : Int)), (24, (-1 : Int)), (29, (-1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part3_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [734, 761, 884, 1110, 1115, 1160, 1162, 1164, 1165, 1167, 1171, 1191] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part3, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part0_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part1_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part2_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse19_part3_sub
end ProofLab.Erdos1011N41
