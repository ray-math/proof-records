import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part4 : List Erdos1011Row := [⟨[(29, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part4_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part4 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 501 149 2) [676, 687, 701, 702, 712, 713, 715, 716, 720, 722, 725, 728] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part4, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part5 : List Erdos1011Row := [⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part5_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part5 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 501 149 2) [730, 733, 735, 737, 740, 747, 752, 773, 775, 782, 790, 794] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part5, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part6 : List Erdos1011Row := [⟨[(9, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part6_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part6 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 501 149 2) [802, 805, 807, 808, 816, 818, 824, 827, 829, 897, 902, 910] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part6, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part7 : List Erdos1011Row := [⟨[(67, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part7_eq : erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part7 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 501 149 2) [911, 918, 929, 935, 946, 958, 970, 983, 984, 985, 996, 998] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part7, r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part4_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part5_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part6_sub
#print axioms erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_part7_sub
end ProofLab.Erdos1011N41
