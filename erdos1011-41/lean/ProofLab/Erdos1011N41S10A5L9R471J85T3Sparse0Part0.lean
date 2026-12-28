import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (18, (1 : Int)), (48, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(16, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (36, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(27, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part0_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part0 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [0, 2, 5, 36, 40, 41, 49, 52, 58, 64, 66, 82] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part0, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part1 : List Erdos1011Row := [⟨[(36, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(25, (1 : Int)), (137, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part1_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part1 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [94, 100, 107, 116, 120, 152, 161, 179, 183, 199, 200, 201] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part1, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part2 : List Erdos1011Row := [⟨[(26, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (245, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part2_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part2 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [203, 204, 214, 220, 230, 243, 251, 259, 264, 265, 270, 275] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part2, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part3 : List Erdos1011Row := [⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part3_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part3 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [300, 318, 320, 331, 346, 354, 368, 369, 372, 376, 385, 386] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part3, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part0_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part1_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part2_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part3_sub
end ProofLab.Erdos1011N41
