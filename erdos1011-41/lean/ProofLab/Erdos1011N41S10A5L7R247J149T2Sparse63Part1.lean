import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part4 : List Erdos1011Row := [⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(678, (1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part4_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part4 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [702, 719, 728, 729, 744, 776, 782, 804, 818, 829, 830, 875] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part4, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part5 : List Erdos1011Row := [⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (885, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part5_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part5 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [901, 923, 941, 968, 977, 987, 995, 997, 1009, 1023, 1028, 1033] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part5, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part6 : List Erdos1011Row := [⟨[(49, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part6_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part6 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [1034, 1037, 1063, 1076, 1080, 1093, 1102, 1103, 1104, 1121, 1128, 1146] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part6, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part7 : List Erdos1011Row := [⟨[(78, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part7_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part7 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [1174, 1189, 1194, 1197, 1206, 1210, 1222, 1229, 1234, 1245, 1246, 1250] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part7, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part4_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part5_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part6_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse63_part7_sub
end ProofLab.Erdos1011N41
