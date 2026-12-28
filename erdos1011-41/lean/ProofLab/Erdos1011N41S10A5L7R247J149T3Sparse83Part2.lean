import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part8 : List Erdos1011Row := [⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part8_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part8 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [1016, 1023, 1029, 1034, 1039, 1043, 1057, 1068, 1074, 1076, 1078, 1081] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part8, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part9 : List Erdos1011Row := [⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part9_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part9 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [1083, 1104, 1115, 1120, 1123, 1125, 1140, 1151, 1159, 1173, 1182, 1187] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part9, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part10 : List Erdos1011Row := [⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part10_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part10 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [1195, 1200, 1207, 1210, 1213, 1218, 1229, 1234, 1242, 1245, 1256, 1264] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part10, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part11 : List Erdos1011Row := [⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part11_eq : erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part11 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 3) [1267, 1276, 1282, 1298, 1309, 1320, 1327, 1338, 1344, 1353, 1360, 1366] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part11, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part8_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part9_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part10_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t3_sparse83_part11_sub
end ProofLab.Erdos1011N41
