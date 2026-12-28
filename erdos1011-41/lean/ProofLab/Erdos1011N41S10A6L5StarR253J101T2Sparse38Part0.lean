import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(9, (1 : Int)), (19, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int)), (27, (1 : Int)), (47, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part0_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [0, 1, 3, 5, 7, 8, 18, 36, 64, 67, 72, 85] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part1 : List Erdos1011Row := [⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (78, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int)), (184, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (212, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part1_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [86, 87, 129, 135, 136, 137, 217, 237, 238, 259, 273, 305] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part2 : List Erdos1011Row := [⟨[(57, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part2_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [348, 351, 359, 362, 403, 404, 418, 488, 490, 494, 512, 533] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part3 : List Erdos1011Row := [⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part3_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [534, 540, 564, 565, 579, 621, 666, 668, 671, 680, 688, 691] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part3, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part0_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part1_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part2_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse38_part3_sub
end ProofLab.Erdos1011N41
