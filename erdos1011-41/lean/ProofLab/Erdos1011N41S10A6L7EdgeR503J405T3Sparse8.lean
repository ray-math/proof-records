import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(4, (1 : Int)), (5, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (24, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(38, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (137, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (140, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part0_eq : erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part0 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 3) [0, 5, 6, 8, 21, 37, 40, 41, 64, 67, 75, 87, 88, 100, 110, 111, 120, 121, 122, 123, 133, 154, 157, 163] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part0, r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part1 : List Erdos1011Row := [⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (172, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(614, (1 : Int)), (19, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part1_eq : erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part1 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 3) [164, 172, 175, 176, 203, 232, 245, 259, 321, 352, 365, 375, 456, 507, 529, 551, 568, 579, 583, 634, 635, 636, 638, 646] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part1, r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part2 : List Erdos1011Row := [⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(654, (1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part2_eq : erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part2 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 3) [650, 651, 652, 654, 675, 677, 681, 682, 683, 690, 695, 696, 697, 698, 700, 706, 709, 711, 714, 716, 717, 723, 724, 725] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part2, r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part3 : List Erdos1011Row := [⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(686, (1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(110, (2 : Int)), (140, (2 : Int)), (142, (2 : Int)), (172, (2 : Int)), (174, (2 : Int)), (614, (2 : Int)), (622, (4 : Int)), (644, (2 : Int)), (646, (2 : Int)), (652, (4 : Int)), (654, (4 : Int)), (676, (2 : Int)), (678, (2 : Int)), (684, (4 : Int)), (686, (4 : Int)), (1017, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part3_eq : erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part3 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 3) [726, 727, 730, 731, 781, 832, 854, 876, 986, 1037, 1059, 1081, 1210, 1272, 1276, 1279, 1291, 1325, 1357, 1533, 1713, 1714, 1715, 1717] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part3, r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part4 : List Erdos1011Row := [⟨[(28, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part4_eq : erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part4 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 3) [1718, 1719, 1720, 1722] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part4, r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part5 : List Erdos1011Row := [⟨[(13, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (35, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (137, (1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (365, (1 : Int)), (389, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (493, (1 : Int)), (517, (1 : Int)), (521, (1 : Int)), (525, (1 : Int)), (621, (1 : Int)), (645, (1 : Int)), (649, (1 : Int)), (653, (1 : Int)), (749, (1 : Int)), (773, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (877, (1 : Int)), (901, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (1005, (1 : Int)), (1029, (1 : Int)), (1033, (1 : Int)), (1037, (1 : Int))], none, some (28 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part5, r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part5,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 2, 1, 2, 1, 2, 2, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part0 ++ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part1 ++ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part2 ++ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part3 ++ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part4 ++ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part5)))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8, r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part0 ++ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part1 ++ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part2 ++ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part3 ++ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part4 ++ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part5))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part4_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_part5_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_subset
end ProofLab.Erdos1011N41
