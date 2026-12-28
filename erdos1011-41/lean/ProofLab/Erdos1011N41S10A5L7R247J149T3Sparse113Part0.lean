import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(4, (1 : Int)), (5, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part0_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [0, 2, 3, 21, 26, 36, 40, 49, 64, 75, 85, 100] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part1 : List Erdos1011Row := [⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(4, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (377, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part1_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [110, 228, 230, 330, 331, 351, 376, 377, 403, 404, 450, 460] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part2 : List Erdos1011Row := [⟨[(48, (1 : Int)), (501, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(628, (1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part2_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [479, 491, 493, 502, 504, 505, 642, 650, 655, 656, 657, 677] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part2, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part3 : List Erdos1011Row := [⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part3_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part3 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [702, 720, 721, 722, 730, 776, 782, 785, 804, 818, 829, 964] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part3, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part0_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part1_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part2_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse113_part3_sub
end ProofLab.Erdos1011N41
