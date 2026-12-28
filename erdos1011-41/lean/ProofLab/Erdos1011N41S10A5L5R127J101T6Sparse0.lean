import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(9, (1 : Int)), (19, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (24, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(19, (1 : Int)), (29, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (39, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part0_eq : erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 6) [0, 1, 3, 4, 7, 8, 37, 38, 39, 42, 43, 64, 69, 85, 86, 459, 465, 616, 617, 676, 678, 679, 701, 703] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part1 : List Erdos1011Row := [⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part1_eq : erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 6) [770, 786, 787, 803, 804, 805, 851, 852, 853, 942, 945, 1018, 1023, 1043, 1045, 1071, 1075, 1158, 1244, 1247, 1318, 1331, 1333, 1350] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part2 : List Erdos1011Row := [⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part2_eq : erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 6) [1398, 1400, 1489, 1492, 1570, 1587, 1625, 1638, 1640, 1656, 1702, 1705, 1796, 1799, 1872, 1877, 1894, 1897, 1935, 1936, 1938, 1939, 1952, 1955] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part3 : List Erdos1011Row := [⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(329, (2 : Int)), (457, (2 : Int)), (486, (2 : Int)), (492, (2 : Int)), (500, (2 : Int)), (521, (2 : Int)), (553, (2 : Int)), (581, (2 : Int)), (584, (2 : Int)), (713, (2 : Int)), (742, (2 : Int)), (748, (2 : Int)), (756, (2 : Int)), (777, (2 : Int)), (809, (2 : Int)), (837, (2 : Int)), (840, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (884, (2 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (968, (2 : Int)), (998, (4 : Int)), (1001, (2 : Int)), (1004, (4 : Int)), (1006, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (1029, (2 : Int)), (1032, (2 : Int)), (1061, (2 : Int)), (1064, (2 : Int)), (1092, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (12 : Int)⟩,
    ⟨[(329, (1 : Int)), (457, (1 : Int)), (486, (2 : Int)), (492, (2 : Int)), (500, (2 : Int)), (521, (1 : Int)), (553, (1 : Int)), (581, (1 : Int)), (584, (1 : Int)), (713, (1 : Int)), (742, (2 : Int)), (748, (2 : Int)), (756, (2 : Int)), (777, (1 : Int)), (809, (1 : Int)), (837, (1 : Int)), (840, (1 : Int)), (870, (2 : Int)), (876, (2 : Int)), (884, (2 : Int)), (905, (1 : Int)), (937, (1 : Int)), (965, (1 : Int)), (968, (1 : Int)), (998, (4 : Int)), (1001, (1 : Int)), (1004, (4 : Int)), (1006, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (1029, (1 : Int)), (1032, (1 : Int)), (1061, (1 : Int)), (1064, (1 : Int)), (1092, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-5 : Int)⟩,
    ⟨[(329, (2 : Int)), (457, (2 : Int)), (486, (1 : Int)), (492, (1 : Int)), (500, (1 : Int)), (521, (2 : Int)), (553, (2 : Int)), (581, (2 : Int)), (584, (2 : Int)), (713, (2 : Int)), (742, (1 : Int)), (748, (1 : Int)), (756, (1 : Int)), (777, (2 : Int)), (809, (2 : Int)), (837, (2 : Int)), (840, (2 : Int)), (870, (1 : Int)), (876, (1 : Int)), (884, (1 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (968, (2 : Int)), (998, (3 : Int)), (1001, (2 : Int)), (1004, (3 : Int)), (1012, (3 : Int)), (1029, (2 : Int)), (1032, (2 : Int)), (1061, (2 : Int)), (1064, (2 : Int)), (1092, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (8 : Int)⟩,
    ⟨[(329, (1 : Int)), (457, (1 : Int)), (486, (1 : Int)), (492, (1 : Int)), (500, (1 : Int)), (521, (1 : Int)), (553, (1 : Int)), (581, (1 : Int)), (584, (1 : Int)), (713, (1 : Int)), (742, (1 : Int)), (748, (1 : Int)), (756, (1 : Int)), (777, (1 : Int)), (809, (1 : Int)), (837, (1 : Int)), (840, (1 : Int)), (870, (1 : Int)), (876, (1 : Int)), (884, (1 : Int)), (905, (1 : Int)), (937, (1 : Int)), (965, (1 : Int)), (968, (1 : Int)), (998, (3 : Int)), (1001, (1 : Int)), (1004, (3 : Int)), (1012, (3 : Int)), (1029, (1 : Int)), (1032, (1 : Int)), (1061, (1 : Int)), (1064, (1 : Int)), (1092, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-9 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part3_eq : erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 6) [1960, 1961, 1963, 1965, 1979, 1985, 1989, 1991, 1992, 1993, 1994, 1996, 2028, 2031, 2050, 2090, 2093, 2112, 2115, 2148, 2244, 2245, 2265, 2266] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part4 : List Erdos1011Row := [⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part4_eq : erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 6) [2384, 2385, 2386, 2387, 2388, 2389] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part5 : List Erdos1011Row := [⟨[(1445, (1 : Int)), (421, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1477, (1 : Int)), (453, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part5_eq : erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part5 = erdos1011LPSelectRows (coverPreRows 10 5 127 6 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [68, 79] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part5_eq] at hr
  apply cover_into_rows (k := 4)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l5_R127J101t6_sparse0 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part0 ++ (erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part1 ++ (erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part2 ++ (erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part3 ++ (erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part4 ++ erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part5)))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R127J101t6_sparse0, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part0 ++ (erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part1 ++ (erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part2 ++ (erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part3 ++ (erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part4 ++ erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part5))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part4_sub r h
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_part5_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_subset
end ProofLab.Erdos1011N41
