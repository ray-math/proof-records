import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse4)
    (cert := [(0, true, 1), (1, true, 2), (2, true, 3), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (19, true, 1), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 1), (27, true, 2), (28, true, 1), (29, true, 8), (31, true, 1), (33, true, 19), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (43, true, 2), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 2), (50, true, 1), (51, true, 2), (53, true, 1), (54, true, 1), (56, true, 4), (57, true, 3), (58, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (64, true, 1), (65, true, 1), (66, true, 2), (68, true, 1), (69, true, 1), (70, true, 1), (72, true, 2), (73, true, 2), (76, true, 1), (78, true, 1), (79, true, 3), (80, true, 3), (81, true, 3), (82, true, 3), (83, true, 3), (84, true, 2), (85, true, 1), (113, false, 20), (114, true, 10), (115, true, 2), (116, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse4)
    (cert := [(0, true, 210), (1, true, 84), (2, true, 168), (3, true, 84), (4, true, 84), (5, true, 84), (6, true, 117), (7, true, 126), (9, true, 84), (10, true, 84), (11, true, 84), (12, true, 51), (13, true, 51), (14, true, 18), (15, true, 51), (16, true, 18), (18, true, 5), (20, true, 5), (21, true, 289), (22, true, 289), (23, true, 289), (24, true, 289), (26, true, 5), (27, true, 210), (28, true, 51), (30, true, 210), (31, true, 51), (32, true, 18), (33, true, 1958), (34, true, 18), (35, true, 84), (36, true, 84), (37, true, 84), (38, true, 84), (39, true, 84), (40, true, 84), (42, true, 84), (44, true, 84), (45, true, 84), (46, true, 84), (47, true, 84), (48, true, 36), (49, true, 99), (51, true, 135), (52, true, 2), (53, true, 20), (55, true, 80), (56, true, 214), (57, true, 181), (59, true, 84), (61, true, 84), (62, true, 84), (63, true, 84), (65, true, 84), (67, true, 84), (68, true, 84), (69, true, 84), (71, true, 84), (72, true, 84), (74, true, 42), (75, true, 42), (76, true, 84), (77, true, 9), (78, true, 33), (79, true, 294), (80, true, 294), (81, true, 294), (82, true, 294), (83, true, 294), (84, true, 84), (86, true, 79), (87, true, 5), (88, true, 5), (89, true, 5), (90, true, 84), (91, true, 84), (92, true, 84), (93, true, 84), (94, true, 84), (95, true, 84), (96, true, 84), (97, true, 84), (98, true, 84), (99, true, 84), (100, true, 79), (101, true, 79), (102, true, 84), (103, true, 84), (104, true, 84), (105, true, 84), (106, true, 84), (107, true, 84), (108, true, 84), (109, true, 84), (110, true, 79), (111, true, 79), (112, true, 5), (113, false, 2009), (114, true, 1072), (115, true, 210), (116, true, 210)])
    (bcert := [(1252, false, 79), (1253, false, 79), (1254, false, 79), (1256, false, 79), (1257, false, 79), (1260, false, 79), (1261, false, 79), (1262, false, 79), (1268, false, 79), (1272, false, 74), (1284, false, 79), (1285, false, 79), (1286, false, 79), (1288, false, 79), (1289, false, 79), (1292, false, 79), (1293, false, 79), (1294, false, 79), (1300, false, 74), (1304, false, 74), (1316, false, 79), (1317, false, 79), (1318, false, 79), (1320, false, 79), (1321, false, 79), (1324, false, 79), (1325, false, 79), (1326, false, 79), (1332, false, 74), (1336, false, 74), (1348, false, 79), (1349, false, 79), (1350, false, 79), (1352, false, 79), (1353, false, 79), (1356, false, 79), (1357, false, 79), (1358, false, 79), (1364, false, 74), (1368, false, 74)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
