import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part4 : List Erdos1011Row := [⟨[(552, (1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(564, (1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part4_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part4 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [582, 599, 607, 610, 611, 612, 613, 617, 632, 633, 634, 635] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part4, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part5 : List Erdos1011Row := [⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(678, (1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part5_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part5 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [637, 641, 655, 658, 664, 676, 681, 694, 702, 705, 718, 719] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part5, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part6 : List Erdos1011Row := [⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part6_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part6 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [729, 743, 757, 775, 784, 790, 802, 808, 816, 827, 832, 839] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part6, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part7 : List Erdos1011Row := [⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part7_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part7 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [846, 853, 858, 864, 871, 882, 893, 902, 924, 940, 969, 978] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part7, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part4_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part5_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part6_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part7_sub
end ProofLab.Erdos1011N41
