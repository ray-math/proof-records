import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part4 : List Erdos1011Row := [⟨[(564, (1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(628, (1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (629, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part4_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part4 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [607, 616, 637, 641, 655, 656, 657, 661, 669, 676, 685, 686] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part4, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part5 : List Erdos1011Row := [⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(678, (1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part5_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part5 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [687, 697, 701, 702, 718, 719, 725, 728, 730, 740, 744, 752] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part5, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part6 : List Erdos1011Row := [⟨[(740, (1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part6_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part6 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [756, 775, 787, 798, 805, 812, 816, 824, 827, 841, 863, 878] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part6, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part7 : List Erdos1011Row := [⟨[(79, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(870, (1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part7_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part7 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [899, 906, 910, 920, 931, 938, 949, 960, 967, 970, 978, 989] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part7, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part4_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part5_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part6_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse12_part7_sub
end ProofLab.Erdos1011N41
