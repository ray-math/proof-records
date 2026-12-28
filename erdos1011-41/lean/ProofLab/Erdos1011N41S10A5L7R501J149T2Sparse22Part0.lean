import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(6, (1 : Int)), (8, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part0_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 501 149 2) [0, 1, 3, 6, 26, 31, 36, 41, 49, 64, 68, 75] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part1 : List Erdos1011Row := [⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (58, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (-1 : Int)), (15, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part1_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 501 149 2) [85, 88, 100, 102, 110, 111, 123, 168, 169, 180, 229, 329] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part2 : List Erdos1011Row := [⟨[(17, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part2_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 501 149 2) [563, 566, 568, 570, 637, 638, 677, 685, 687, 702, 713, 716] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part2, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part3 : List Erdos1011Row := [⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part3_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part3 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 501 149 2) [722, 730, 733, 735, 773, 775, 782, 794, 802, 805, 807, 816] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part3, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part0_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part1_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part2_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_part3_sub
end ProofLab.Erdos1011N41
