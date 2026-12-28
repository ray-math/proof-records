import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(4, (1 : Int)), (5, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (9, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (35, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(26, (1 : Int)), (36, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(27, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (79, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(79, (1 : Int)), (89, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(6, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part0_eq : erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part0 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 981 85 2) [0, 1, 3, 15, 21, 26, 34, 36, 38, 39, 49, 58, 64, 65, 66, 82, 100, 107, 110, 116, 117, 119, 120, 201] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part0, r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part1 : List Erdos1011Row := [⟨[(24, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part1_eq : erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part1 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 981 85 2) [202, 203, 223, 225, 254, 256, 270, 282, 283, 284, 285, 294, 295, 296, 300, 311, 312, 314, 318, 324, 325, 326, 327, 331] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part1, r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part2 : List Erdos1011Row := [⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part2_eq : erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part2 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 981 85 2) [339, 344, 346, 354, 355, 373, 386, 387, 389, 417, 418, 433, 444, 446, 447, 449, 672, 686, 687, 689, 700, 701, 714, 740] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part2, r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part3 : List Erdos1011Row := [⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(185, (2 : Int)), (238, (1 : Int)), (262, (1 : Int)), (268, (1 : Int)), (270, (3 : Int)), (366, (1 : Int)), (390, (1 : Int)), (396, (1 : Int)), (398, (3 : Int)), (622, (1 : Int)), (646, (1 : Int)), (652, (1 : Int)), (654, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-24 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part3_eq : erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part3 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 981 85 2) [741, 743, 754, 755, 757, 768, 777, 779, 782, 799, 802, 914, 1035, 1036, 1038, 1040] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part3, r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part4 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (35, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int)), (374, (1 : Int)), (392, (1 : Int)), (422, (1 : Int)), (428, (1 : Int)), (430, (1 : Int)), (438, (1 : Int)), (872, (1 : Int)), (884, (1 : Int)), (886, (1 : Int)), (888, (1 : Int)), (904, (1 : Int)), (932, (1 : Int)), (934, (1 : Int)), (936, (1 : Int)), (940, (1 : Int)), (942, (1 : Int)), (948, (1 : Int)), (950, (1 : Int)), (952, (1 : Int))], none, some (18 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part4, r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part4,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 1, 0, 1, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l9_R981J85t2_sparse4 : List Erdos1011Row := (erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part0 ++ (erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part1 ++ (erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part2 ++ (erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part3 ++ erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part4))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_subset : ∀ r ∈ erdos1011LP_n41_s10a5l9_R981J85t2_sparse4, r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part0 ++ (erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part1 ++ (erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part2 ++ (erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part3 ++ erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part4)))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part3_sub r h
  exact erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_part4_sub r hr
#print axioms erdos1011LP_n41_s10a5l9_R981J85t2_sparse4_subset
end ProofLab.Erdos1011N41
