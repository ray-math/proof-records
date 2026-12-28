import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (24, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(4, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part0_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [0, 3, 26, 36, 37, 49, 64, 75, 85, 100, 110, 228] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part1 : List Erdos1011Row := [⟨[(24, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (377, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (377, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part1_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [230, 241, 330, 331, 349, 351, 369, 376, 377, 379, 405, 418] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part2 : List Erdos1011Row := [⟨[(48, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (501, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (501, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (501, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part2_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [422, 448, 450, 457, 460, 465, 467, 469, 477, 479, 480, 491] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part2, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part3 : List Erdos1011Row := [⟨[(48, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part3_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part3 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [493, 499, 502, 504, 505, 511, 533, 550, 637, 641, 655, 656] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part3, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part0_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part1_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part2_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse84_part3_sub
end ProofLab.Erdos1011N41
