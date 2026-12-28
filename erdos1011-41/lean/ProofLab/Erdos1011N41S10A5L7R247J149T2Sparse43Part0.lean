import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (18, (1 : Int)), (48, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(17, (1 : Int)), (18, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(26, (1 : Int)), (28, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part0_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [0, 1, 3, 6, 36, 41, 43, 52, 61, 64, 75, 80] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part1 : List Erdos1011Row := [⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(67, (1 : Int)), (68, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part1_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [85, 87, 100, 110, 111, 116, 184, 236, 241, 242, 244, 249] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part2 : List Erdos1011Row := [⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part2_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [276, 277, 298, 330, 331, 376, 405, 504, 594, 605, 655, 656] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part2, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part3 : List Erdos1011Row := [⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(870, (1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part3_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part3 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [702, 720, 721, 722, 728, 729, 827, 829, 962, 967, 968, 995] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part3, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part0_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part1_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part2_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse43_part3_sub
end ProofLab.Erdos1011N41
