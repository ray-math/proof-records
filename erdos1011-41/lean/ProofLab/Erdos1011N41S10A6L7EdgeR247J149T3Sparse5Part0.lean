import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (17, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part0_eq : erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part0 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 247 149 3) [0, 3, 4, 5, 36, 39, 40, 43, 49, 54, 58, 64] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part0, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part1 : List Erdos1011Row := [⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part1_eq : erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part1 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 247 149 3) [75, 85, 100, 110, 120, 121, 122, 123, 180, 203, 216, 226] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part1, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part2 : List Erdos1011Row := [⟨[(47, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (377, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (377, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part2_eq : erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part2 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 247 149 3) [228, 232, 240, 247, 256, 259, 296, 321, 326, 335, 347, 348] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part2, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part3 : List Erdos1011Row := [⟨[(5, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part3_eq : erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part3 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 247 149 3) [352, 360, 367, 372, 373, 376, 399, 401, 415, 444, 446, 455] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part3, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part0_sub
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part1_sub
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part2_sub
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_part3_sub
end ProofLab.Erdos1011N41
