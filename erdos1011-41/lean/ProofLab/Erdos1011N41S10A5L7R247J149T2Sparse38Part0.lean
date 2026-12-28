import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (24, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (29, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part0_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [0, 3, 5, 15, 36, 37, 38, 49, 64, 78, 85, 87] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part1 : List Erdos1011Row := [⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (59, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (59, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part1_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [100, 103, 114, 126, 184, 220, 238, 246, 253, 276, 298, 300] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part2 : List Erdos1011Row := [⟨[(13, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part2_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [329, 331, 376, 377, 403, 405, 499, 504, 583, 585, 586, 587] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part2, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part3 : List Erdos1011Row := [⟨[(78, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part3_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part3 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [588, 638, 655, 656, 678, 701, 702, 718, 727, 728, 730, 827] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part3, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part0_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part1_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part2_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse38_part3_sub
end ProofLab.Erdos1011N41
