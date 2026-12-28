import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(9, (1 : Int)), (19, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (17, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (49, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (59, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part0_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [0, 3, 7, 36, 38, 58, 64, 75, 85, 89, 100, 103] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part1 : List Erdos1011Row := [⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(25, (1 : Int)), (137, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part1_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [110, 159, 184, 185, 220, 230, 236, 238, 244, 246, 251, 253] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part2 : List Erdos1011Row := [⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (377, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (501, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part2_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [276, 300, 330, 349, 376, 404, 405, 448, 451, 457, 480, 494] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part2, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part3 : List Erdos1011Row := [⟨[(28, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(628, (1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(648, (1 : Int)), (25, (-1 : Int)), (29, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part3_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part3 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [502, 504, 505, 550, 637, 642, 651, 655, 657, 674, 688, 701] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part3, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part0_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part1_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part2_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse13_part3_sub
end ProofLab.Erdos1011N41
