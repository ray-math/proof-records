import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part8 : List Erdos1011Row := [⟨[(38, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part8_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part8 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [1074, 1075, 1076, 1077, 1083, 1102, 1103, 1104, 1120, 1123, 1124, 1145] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part8, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part9 : List Erdos1011Row := [⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part9_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part9 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [1173, 1186, 1195, 1203, 1206, 1213, 1234, 1242, 1250, 1263, 1283, 1305] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part9, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part10 : List Erdos1011Row := [⟨[(249, (2 : Int)), (366, (1 : Int)), (377, (2 : Int)), (396, (1 : Int)), (428, (1 : Int)), (489, (2 : Int)), (493, (2 : Int)), (501, (2 : Int)), (504, (2 : Int)), (505, (4 : Int)), (622, (1 : Int)), (633, (2 : Int)), (652, (1 : Int)), (684, (1 : Int)), (745, (2 : Int)), (749, (2 : Int)), (757, (2 : Int)), (760, (2 : Int)), (761, (4 : Int)), (870, (1 : Int)), (873, (2 : Int)), (877, (2 : Int)), (878, (3 : Int)), (885, (2 : Int)), (888, (2 : Int)), (889, (4 : Int)), (900, (1 : Int)), (908, (3 : Int)), (932, (1 : Int)), (940, (3 : Int)), (997, (2 : Int)), (1000, (2 : Int)), (1001, (4 : Int)), (1004, (2 : Int)), (1005, (4 : Int)), (1012, (2 : Int)), (1013, (4 : Int)), (1016, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (36 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part10_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part10 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [1484, 1605, 1606, 1608, 1609, 1610] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part10, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part11 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (36, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (141, (1 : Int)), (182, (1 : Int)), (246, (1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (310, (1 : Int)), (374, (1 : Int)), (389, (1 : Int)), (392, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (438, (1 : Int)), (502, (1 : Int)), (517, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (525, (1 : Int)), (566, (1 : Int)), (630, (1 : Int)), (645, (1 : Int)), (648, (1 : Int)), (649, (1 : Int)), (653, (1 : Int)), (694, (1 : Int)), (758, (1 : Int)), (773, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (822, (1 : Int)), (886, (1 : Int)), (901, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (950, (1 : Int)), (1014, (1 : Int)), (1029, (1 : Int)), (1032, (1 : Int))], none, some (40 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part11, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part11,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 2, 0, 1, 2, 2, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part8_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part9_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part10_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_part11_sub
end ProofLab.Erdos1011N41
