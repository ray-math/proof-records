import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part0 : List Erdos1011Row := [⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part0_eq : erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part0 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 191 149 3) [5, 8, 26, 49, 64, 67, 75, 85, 100, 110, 120, 121, 122, 391, 393, 399, 495, 498, 634, 637, 638, 683, 717, 725] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part0, r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part1 : List Erdos1011Row := [⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(942, (1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (36, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part1_eq : erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part1 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 191 149 3) [823, 825, 950, 953, 964, 965, 979, 1028, 1030, 1033, 1034, 1102, 1103, 1106, 1116, 1117, 1118, 1119, 1121, 1122, 1123, 1124, 1127, 1155] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part1, r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part2 : List Erdos1011Row := [⟨[(49, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(422, (2 : Int)), (428, (2 : Int)), (505, (2 : Int)), (568, (2 : Int)), (678, (2 : Int)), (684, (2 : Int)), (761, (2 : Int)), (824, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (889, (2 : Int)), (900, (2 : Int)), (934, (4 : Int)), (940, (4 : Int)), (942, (2 : Int)), (952, (2 : Int)), (1001, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (1017, (4 : Int)), (1064, (2 : Int)), (1076, (2 : Int)), (1080, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (0 : Int)⟩,
    ⟨[(422, (2 : Int)), (428, (2 : Int)), (505, (1 : Int)), (568, (1 : Int)), (678, (2 : Int)), (684, (2 : Int)), (761, (1 : Int)), (824, (1 : Int)), (870, (2 : Int)), (876, (2 : Int)), (889, (1 : Int)), (900, (2 : Int)), (934, (4 : Int)), (940, (4 : Int)), (942, (2 : Int)), (952, (1 : Int)), (1001, (1 : Int)), (1013, (1 : Int)), (1016, (1 : Int)), (1017, (3 : Int)), (1064, (1 : Int)), (1076, (1 : Int)), (1080, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-9 : Int)⟩,
    ⟨[(422, (2 : Int)), (428, (2 : Int)), (678, (2 : Int)), (684, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (900, (2 : Int)), (934, (4 : Int)), (940, (4 : Int)), (942, (2 : Int)), (1017, (2 : Int)), (1080, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-18 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part2_eq : erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part2 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 191 149 3) [1158, 1190, 1194, 1237, 1240, 1260, 1263, 1271, 1276, 1278, 1403, 1404, 1441, 1442, 1469, 1470, 1473, 1573, 1574, 1575, 1713, 1717] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part2, r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part0 ++ (erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part1 ++ erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part2))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4, r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part0 ++ (erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part1 ++ erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part2)) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part1_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_part2_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse4_subset
end ProofLab.Erdos1011N41
