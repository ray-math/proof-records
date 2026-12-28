import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part8 : List Erdos1011Row := [⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(740, (1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part8_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part8 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [728, 729, 730, 743, 752, 756, 757, 763, 775, 780, 785, 787] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part8, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part9 : List Erdos1011Row := [⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part9_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part9 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [790, 794, 804, 805, 808, 812, 816, 827, 830, 832, 836, 841] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part9, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part10 : List Erdos1011Row := [⟨[(17, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part10_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part10 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [844, 850, 858, 863, 871, 873, 876, 884, 888, 895, 899, 901] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part10, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part11 : List Erdos1011Row := [⟨[(79, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part11_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part11 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [906, 913, 920, 924, 931, 938, 942, 949, 954, 962, 963, 968] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part11, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part8_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part9_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part10_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse43_part11_sub
end ProofLab.Erdos1011N41
