import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (18, (1 : Int)), (48, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part0_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part0 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [0, 1, 3, 5, 36, 38, 41, 52, 64, 82, 85, 94] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part0, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part1 : List Erdos1011Row := [⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (137, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (245, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part1_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part1 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [100, 107, 110, 116, 151, 161, 177, 192, 204, 214, 231, 243] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part1, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part2 : List Erdos1011Row := [⟨[(47, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (388, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part2_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part2 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [246, 264, 265, 270, 273, 300, 302, 308, 314, 319, 331, 339] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part2, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part3 : List Erdos1011Row := [⟨[(18, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(436, (1 : Int)), (46, (-1 : Int)), (48, (-1 : Int)), (68, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part3_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part3 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [345, 346, 349, 351, 354, 355, 358, 369, 373, 387, 389, 407] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part3, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part0_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part1_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part2_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse3_part3_sub
end ProofLab.Erdos1011N41
