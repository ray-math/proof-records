import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part8 : List Erdos1011Row := [⟨[(9, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part8_eq : erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part8 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 247 149 3) [820, 823, 828, 829, 834, 856, 865, 872, 874, 876, 887, 900] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part8, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part9 : List Erdos1011Row := [⟨[(67, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part9_eq : erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part9 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 247 149 3) [907, 912, 923, 932, 936, 954, 961, 964, 965, 974, 985, 991] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part9, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part10 : List Erdos1011Row := [⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (885, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part10_eq : erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part10 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 247 149 3) [992, 993, 994, 1003, 1025, 1029, 1033, 1034, 1039, 1061, 1071, 1072] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part10, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part11 : List Erdos1011Row := [⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part11_eq : erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part11 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 247 149 3) [1073, 1076, 1079, 1098, 1099, 1116, 1118, 1119, 1120, 1141, 1169, 1190] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part11, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part8_sub
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part9_sub
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part10_sub
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse15_part11_sub
end ProofLab.Erdos1011N41
