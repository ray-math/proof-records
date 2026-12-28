import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (17, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (39, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (137, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (137, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part0_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [0, 36, 39, 49, 58, 64, 85, 98, 100, 110, 158, 159] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part1 : List Erdos1011Row := [⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (377, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part1_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [184, 185, 229, 236, 238, 249, 251, 275, 298, 299, 330, 349] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part2 : List Erdos1011Row := [⟨[(48, (1 : Int)), (377, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (501, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (501, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part2_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [352, 369, 377, 403, 405, 451, 457, 460, 477, 479, 494, 499] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part2, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part3 : List Erdos1011Row := [⟨[(28, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part3_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part3 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [502, 511, 514, 539, 550, 637, 642, 651, 656, 658, 674, 682] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part3, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part0_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part1_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part2_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse22_part3_sub
end ProofLab.Erdos1011N41
