import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part4 : List Erdos1011Row := [⟨[(48, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part4_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part4 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [504, 507, 511, 519, 525, 536, 546, 551, 563, 576, 590, 591] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part4, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part5 : List Erdos1011Row := [⟨[(67, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(564, (1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part5_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part5 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [593, 594, 595, 598, 599, 607, 615, 638, 641, 642, 656, 664] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part5, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part6 : List Erdos1011Row := [⟨[(29, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(678, (1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part6_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part6 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [676, 681, 685, 686, 687, 690, 697, 701, 702, 705, 718, 719] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part6, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part7 : List Erdos1011Row := [⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part7_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part7 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [727, 730, 744, 763, 775, 785, 787, 790, 804, 807, 816, 827] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part7, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part4_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part5_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part6_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse48_part7_sub
end ProofLab.Erdos1011N41
