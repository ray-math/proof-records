import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(6, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part0_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [0, 1, 5, 64, 67, 85, 86, 245, 543, 548, 572, 629] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part1 : List Erdos1011Row := [⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (454, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(580, (1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part1_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [676, 682, 690, 698, 772, 1008, 1010, 1011, 1012, 1013, 1032, 1033] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part2 : List Erdos1011Row := [⟨[(67, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part2_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1034, 1035, 1036, 1072, 1090, 1094, 1121, 1178, 1224, 1227, 1239, 1247] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part3 : List Erdos1011Row := [⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part3_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [1250, 1318, 1349, 1350, 1351, 1618, 1632, 1638, 1652, 1653, 1654, 1658] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part0_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part1_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part2_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse65_part3_sub
end ProofLab.Erdos1011N41
