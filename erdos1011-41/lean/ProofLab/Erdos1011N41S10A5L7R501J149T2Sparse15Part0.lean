import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(4, (1 : Int)), (5, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (8, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part0_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 501 149 2) [0, 2, 3, 6, 8, 21, 28, 36, 64, 75, 85, 87] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part1 : List Erdos1011Row := [⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (58, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part1_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 501 149 2) [100, 102, 110, 168, 180, 184, 228, 230, 276, 284, 289, 300] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part2 : List Erdos1011Row := [⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(548, (1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part2_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 501 149 2) [331, 399, 415, 418, 429, 525, 527, 528, 530, 571, 577, 579] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part2, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part3 : List Erdos1011Row := [⟨[(78, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part3_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part3 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 501 149 2) [581, 591, 602, 610, 617, 632, 638, 676, 686, 701, 713, 715] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part3, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part0_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part1_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part2_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse15_part3_sub
end ProofLab.Erdos1011N41
