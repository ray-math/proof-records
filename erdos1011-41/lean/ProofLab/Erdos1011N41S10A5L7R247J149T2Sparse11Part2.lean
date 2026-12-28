import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part8 : List Erdos1011Row := [⟨[(9, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (885, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part8_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part8 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [989, 995, 996, 1007, 1012, 1021, 1032, 1038, 1041, 1057, 1063, 1074] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part8, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part9 : List Erdos1011Row := [⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part9_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part9 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [1075, 1076, 1078, 1081, 1104, 1120, 1122, 1145, 1173, 1178, 1187, 1195] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part9, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part10 : List Erdos1011Row := [⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part10_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part10 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [1203, 1213, 1222, 1234, 1237, 1242, 1251, 1264, 1272, 1283, 1291, 1305] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part10, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part11 : List Erdos1011Row := [⟨[(57, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(249, (2 : Int)), (366, (1 : Int)), (377, (2 : Int)), (396, (1 : Int)), (428, (1 : Int)), (489, (2 : Int)), (493, (2 : Int)), (501, (2 : Int)), (504, (2 : Int)), (505, (4 : Int)), (622, (1 : Int)), (633, (2 : Int)), (652, (1 : Int)), (684, (1 : Int)), (745, (2 : Int)), (749, (2 : Int)), (757, (2 : Int)), (760, (2 : Int)), (761, (4 : Int)), (870, (1 : Int)), (873, (2 : Int)), (877, (2 : Int)), (878, (3 : Int)), (885, (2 : Int)), (888, (2 : Int)), (889, (4 : Int)), (900, (1 : Int)), (908, (3 : Int)), (932, (1 : Int)), (940, (3 : Int)), (997, (2 : Int)), (1000, (2 : Int)), (1001, (4 : Int)), (1004, (2 : Int)), (1005, (4 : Int)), (1012, (2 : Int)), (1013, (4 : Int)), (1016, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (36 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part11_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part11 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [1316, 1331, 1484, 1605, 1606, 1608, 1609, 1610] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part11, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part8_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part9_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part10_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_part11_sub
end ProofLab.Erdos1011N41
