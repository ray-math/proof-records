import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (8, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (17, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (28, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (58, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part0_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [0, 3, 4, 15, 33, 36, 58, 64, 82, 85, 86, 113] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part1 : List Erdos1011Row := [⟨[(67, (1 : Int)), (68, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(47, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part1_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [116, 315, 357, 371, 414, 428, 498, 520, 544, 548, 554, 596] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part2 : List Erdos1011Row := [⟨[(48, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part2_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [603, 610, 653, 660, 667, 704, 737, 748, 759, 772, 817, 887] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part3 : List Erdos1011Row := [⟨[(47, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part3_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [898, 909, 981, 993, 1004, 1062, 1090, 1095, 1096, 1244, 1250, 1316] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part0_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part1_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part2_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_part3_sub
end ProofLab.Erdos1011N41
