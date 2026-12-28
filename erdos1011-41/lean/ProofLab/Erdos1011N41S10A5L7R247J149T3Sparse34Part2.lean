import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part8 : List Erdos1011Row := [⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(678, (1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(740, (1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part8_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part8 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [718, 719, 728, 730, 743, 744, 756, 763, 776, 787, 790, 805] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part8, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part9 : List Erdos1011Row := [⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part9_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part9 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [807, 812, 819, 827, 834, 836, 841, 844, 850, 855, 858, 866] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part9, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part10 : List Erdos1011Row := [⟨[(79, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part10_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part10 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [873, 876, 884, 888, 901, 906, 920, 923, 931, 940, 949, 963] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part10, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part11 : List Erdos1011Row := [⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (885, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part11_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part11 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [964, 965, 966, 968, 970, 980, 987, 988, 995, 997, 999, 1006] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part11, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part8_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part9_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part10_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse34_part11_sub
end ProofLab.Erdos1011N41
