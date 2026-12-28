import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part0 : List Erdos1011Row := [⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (19, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (79, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (78, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part0_eq : erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 125 101 2) [5, 8, 36, 39, 40, 41, 57, 64, 68, 85, 86, 132, 134, 135, 137, 452, 688, 693, 787, 789, 801, 802, 839, 842] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part1 : List Erdos1011Row := [⟨[(7, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(708, (1 : Int)), (56, (-1 : Int)), (59, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (708, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part1_eq : erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 125 101 2) [932, 1012, 1018, 1033, 1042, 1046, 1049, 1232, 1240, 1241, 1285, 1287, 1319, 1413, 1415, 1423, 1427, 1558, 1638, 1644, 1660, 1676, 1801, 1802] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part2 : List Erdos1011Row := [⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part2_eq : erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 125 101 2) [1810, 1813, 1918, 1919, 1920, 1945, 2025, 2031, 2047, 2059, 2062, 2063, 2184, 2190, 2192, 2194, 2210, 2213, 2214, 2216, 2221, 2226, 2228, 2230] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part3 : List Erdos1011Row := [⟨[(48, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(329, (2 : Int)), (457, (2 : Int)), (494, (2 : Int)), (502, (2 : Int)), (521, (2 : Int)), (553, (2 : Int)), (581, (2 : Int)), (582, (2 : Int)), (584, (2 : Int)), (585, (4 : Int)), (713, (2 : Int)), (750, (2 : Int)), (758, (2 : Int)), (777, (2 : Int)), (809, (2 : Int)), (837, (2 : Int)), (838, (2 : Int)), (840, (2 : Int)), (841, (4 : Int)), (878, (2 : Int)), (886, (2 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (966, (2 : Int)), (968, (2 : Int)), (969, (4 : Int)), (1001, (2 : Int)), (1004, (2 : Int)), (1006, (4 : Int)), (1012, (2 : Int)), (1014, (4 : Int)), (1029, (2 : Int)), (1030, (2 : Int)), (1032, (2 : Int)), (1033, (4 : Int)), (1061, (2 : Int)), (1062, (2 : Int)), (1064, (2 : Int)), (1065, (4 : Int)), (1092, (2 : Int)), (1093, (4 : Int)), (1094, (4 : Int)), (1096, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (52 : Int)⟩,
    ⟨[(494, (2 : Int)), (502, (2 : Int)), (585, (2 : Int)), (750, (2 : Int)), (758, (2 : Int)), (841, (2 : Int)), (878, (2 : Int)), (886, (2 : Int)), (969, (2 : Int)), (1004, (2 : Int)), (1006, (4 : Int)), (1012, (2 : Int)), (1014, (4 : Int)), (1033, (2 : Int)), (1065, (2 : Int)), (1093, (2 : Int)), (1094, (2 : Int)), (1096, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-8 : Int)⟩,
    ⟨[(494, (1 : Int)), (502, (1 : Int)), (585, (2 : Int)), (750, (1 : Int)), (758, (1 : Int)), (841, (2 : Int)), (878, (1 : Int)), (886, (1 : Int)), (969, (2 : Int)), (1004, (1 : Int)), (1006, (3 : Int)), (1012, (1 : Int)), (1014, (3 : Int)), (1033, (2 : Int)), (1065, (2 : Int)), (1093, (2 : Int)), (1094, (2 : Int)), (1096, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part3_eq : erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 125 101 2) [2231, 2261, 2272, 2283, 2294, 2299, 2399, 2408, 2420, 2432, 2433, 2535, 2549, 2551, 2559, 2560, 2567, 2578, 2583, 2584, 2756, 2758, 2779, 2854] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part3, r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part4 : List Erdos1011Row := [⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part4_eq : erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part4 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 125 101 2) [2855, 2856, 2857, 2858, 2859] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part4, r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part0 ++ (erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part1 ++ (erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part2 ++ (erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part3 ++ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part4))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6, r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part0 ++ (erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part1 ++ (erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part2 ++ (erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part3 ++ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part4)))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part3_sub r h
  exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_part4_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R125J101t2_sparse6_subset
end ProofLab.Erdos1011N41
