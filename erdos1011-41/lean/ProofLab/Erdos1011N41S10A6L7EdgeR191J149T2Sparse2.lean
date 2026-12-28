import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (9, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (59, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part0_eq : erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part0 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 191 149 2) [0, 1, 3, 26, 29, 36, 38, 40, 49, 64, 75, 85, 87, 100, 103, 110, 120, 121, 122, 123, 180, 203, 216, 234] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part0, r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part1 : List Erdos1011Row := [⟨[(25, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part1_eq : erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part1 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 191 149 2) [240, 242, 249, 255, 296, 321, 335, 352, 360, 367, 375, 391, 392, 393, 399, 400, 401, 414, 456, 479, 495, 498, 510, 524] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part1, r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part2 : List Erdos1011Row := [⟨[(57, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(648, (1 : Int)), (25, (-1 : Int)), (29, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(680, (1 : Int)), (26, (-1 : Int)), (29, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part2_eq : erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part2 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 191 149 2) [535, 546, 613, 623, 625, 628, 629, 630, 634, 638, 646, 660, 675, 677, 684, 692, 700, 718, 719, 726, 739, 781, 804, 823] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part2, r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part3 : List Erdos1011Row := [⟨[(49, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part3_eq : erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part3 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 191 149 2) [825, 835, 849, 860, 871, 876, 938, 950, 953, 964, 965, 979, 980, 983, 1008, 1025, 1028, 1029, 1033, 1034, 1037, 1051, 1062, 1076] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part3, r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part4 : List Erdos1011Row := [⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part4_eq : erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part4 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 191 149 2) [1106, 1120, 1131, 1141, 1155, 1158, 1193, 1194, 1206, 1237, 1238, 1241, 1247, 1260, 1262, 1271, 1276, 1279, 1291, 1317, 1333, 1351, 1403, 1404] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part4, r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part5 : List Erdos1011Row := [⟨[(49, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(422, (2 : Int)), (428, (2 : Int)), (505, (2 : Int)), (568, (2 : Int)), (678, (2 : Int)), (684, (2 : Int)), (761, (2 : Int)), (824, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (889, (2 : Int)), (900, (2 : Int)), (934, (4 : Int)), (940, (4 : Int)), (942, (2 : Int)), (952, (2 : Int)), (1001, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (1017, (4 : Int)), (1064, (2 : Int)), (1076, (2 : Int)), (1080, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (2 : Int)⟩,
    ⟨[(422, (2 : Int)), (428, (2 : Int)), (505, (1 : Int)), (568, (1 : Int)), (678, (2 : Int)), (684, (2 : Int)), (761, (1 : Int)), (824, (1 : Int)), (870, (2 : Int)), (876, (2 : Int)), (889, (1 : Int)), (900, (2 : Int)), (934, (4 : Int)), (940, (4 : Int)), (942, (2 : Int)), (952, (1 : Int)), (1001, (1 : Int)), (1013, (1 : Int)), (1016, (1 : Int)), (1017, (3 : Int)), (1064, (1 : Int)), (1076, (1 : Int)), (1080, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-7 : Int)⟩,
    ⟨[(422, (2 : Int)), (428, (2 : Int)), (678, (2 : Int)), (684, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (900, (2 : Int)), (934, (4 : Int)), (940, (4 : Int)), (942, (2 : Int)), (1017, (2 : Int)), (1080, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-16 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part5_eq : erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part5 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 191 149 2) [1442, 1452, 1469, 1470, 1473, 1573, 1574, 1575, 1713, 1714, 1716, 1717, 1718] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part5, r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part6 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (35, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (182, (1 : Int)), (237, (1 : Int)), (246, (1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (310, (1 : Int)), (365, (1 : Int)), (374, (1 : Int)), (389, (1 : Int)), (392, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (438, (1 : Int)), (493, (1 : Int)), (502, (1 : Int)), (517, (1 : Int)), (520, (1 : Int)), (521, (1 : Int)), (525, (1 : Int)), (566, (1 : Int)), (621, (1 : Int)), (630, (1 : Int)), (645, (1 : Int)), (648, (1 : Int)), (649, (1 : Int)), (653, (1 : Int)), (694, (1 : Int)), (749, (1 : Int)), (758, (1 : Int)), (773, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (822, (1 : Int)), (877, (1 : Int)), (886, (1 : Int)), (901, (1 : Int)), (904, (1 : Int)), (905, (1 : Int)), (909, (1 : Int)), (950, (1 : Int)), (1005, (1 : Int)), (1014, (1 : Int)), (1029, (1 : Int)), (1032, (1 : Int)), (1033, (1 : Int)), (1037, (1 : Int)), (1078, (1 : Int))], none, some (49 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part6, r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part6,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 2, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part0 ++ (erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part1 ++ (erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part2 ++ (erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part3 ++ (erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part4 ++ (erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part5 ++ erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part6))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2, r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part0 ++ (erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part1 ++ (erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part2 ++ (erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part3 ++ (erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part4 ++ (erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part5 ++ erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part6)))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part5_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_part6_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_subset
end ProofLab.Erdos1011N41
