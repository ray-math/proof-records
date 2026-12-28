import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part0 : List Erdos1011Row := [⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(4, (1 : Int)), (8, (1 : Int)), (48, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(5, (1 : Int)), (7, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(5, (1 : Int)), (8, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(6, (1 : Int)), (7, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(6, (1 : Int)), (8, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(7, (1 : Int)), (8, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int)), (27, (1 : Int)), (47, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(25, (1 : Int)), (27, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(25, (1 : Int)), (28, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (37, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(36, (1 : Int)), (38, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(46, (1 : Int)), (47, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(46, (1 : Int)), (48, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(56, (1 : Int)), (57, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(56, (1 : Int)), (58, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part0_eq : erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 101 2) [15, 18, 24, 27, 28, 30, 31, 33, 38, 39, 64, 67, 68, 72, 76, 77, 85, 86, 94, 95, 104, 105, 110, 111] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part1 : List Erdos1011Row := [⟨[(57, (1 : Int)), (58, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (16 : Int)⟩,
    ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (118, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (230, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(238, (1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (37, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (238, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(246, (1 : Int)), (14, (-1 : Int)), (17, (-1 : Int)), (47, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(620, (1 : Int)), (39, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part1_eq : erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 101 2) [113, 150, 160, 163, 243, 244, 245, 248, 289, 302, 305, 308, 311, 528, 1081, 1088, 1089, 1090, 1092, 1094, 1095, 1096, 1101, 1121] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part2 : List Erdos1011Row := [⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(750, (1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(756, (1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part2_eq : erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 101 2) [1175, 1176, 1177, 1178, 1224, 1227, 1228, 1231, 1238, 1241, 1244, 1247, 1249, 1250, 1310, 1316, 1317, 1318, 1341, 1345, 1346, 1348, 1356, 1617] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part3 : List Erdos1011Row := [⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(878, (1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(884, (1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(998, (1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(110, (1 : Int)), (118, (1 : Int)), (230, (1 : Int)), (358, (1 : Int)), (620, (1 : Int)), (622, (3 : Int)), (628, (1 : Int)), (630, (3 : Int)), (713, (2 : Int)), (740, (1 : Int)), (742, (3 : Int)), (750, (2 : Int)), (758, (2 : Int)), (868, (1 : Int)), (870, (3 : Int)), (878, (2 : Int)), (886, (2 : Int)), (998, (2 : Int)), (1006, (1 : Int)), (1014, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-22 : Int)⟩,
    ⟨[(201, (2 : Int)), (622, (2 : Int)), (630, (2 : Int)), (649, (2 : Int)), (681, (2 : Int)), (709, (2 : Int)), (710, (2 : Int)), (712, (2 : Int)), (713, (4 : Int)), (742, (2 : Int)), (870, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-24 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part3_eq : erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 101 2) [1623, 1625, 1648, 1652, 1653, 1655, 1663, 1934, 1938, 1939, 1940, 1984, 2001, 2223, 2242] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l5_R509J101t2_sparse2 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part0 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part1 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part2 ++ erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part3)))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J101t2_sparse2, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part0 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part1 ++ (erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part2 ++ erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part3))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part2_sub r h
  exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_part3_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_subset
end ProofLab.Erdos1011N41
