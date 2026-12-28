import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part0_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part0 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [0, 36, 41, 64, 82, 85, 94, 100, 110, 116, 161, 177] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part0, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part1 : List Erdos1011Row := [⟨[(36, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (245, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (245, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part1_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part1 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [179, 182, 191, 192, 214, 215, 219, 220, 230, 231, 233, 235] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part1, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part2 : List Erdos1011Row := [⟨[(47, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (388, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(390, (1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (58, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part2_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part2 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [239, 243, 246, 266, 270, 274, 275, 300, 301, 308, 309, 311] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part2, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part3 : List Erdos1011Row := [⟨[(58, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part3_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part3 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [312, 314, 319, 320, 331, 332, 339, 345, 354, 355, 356, 369] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part3, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part0_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part1_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part2_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse4_part3_sub
end ProofLab.Erdos1011N41
