import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse16)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (10, true, 4), (24, true, 4), (27, true, 4), (29, true, 2), (30, true, 2), (34, true, 6), (39, true, 24), (43, true, 48), (44, true, 22), (45, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (52, true, 2), (56, true, 6), (61, true, 2), (62, true, 2), (65, true, 4), (67, true, 4), (70, true, 2), (72, true, 2), (73, true, 2), (74, true, 24), (80, true, 4), (81, true, 6), (83, true, 6), (86, true, 10), (87, true, 2), (89, true, 10), (90, true, 2), (93, true, 6), (94, true, 2), (96, true, 2), (97, true, 2), (99, true, 1), (101, true, 2), (102, true, 2), (137, true, 24), (140, true, 48), (141, false, 22), (142, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse16)
    (cert := [(0, true, 44), (2, true, 66), (4, true, 11), (5, true, 44), (7, true, 22), (8, true, 66), (9, true, 11), (10, true, 22), (11, true, 22), (12, true, 11), (13, true, 11), (14, true, 22), (15, true, 22), (16, true, 22), (17, true, 27), (18, true, 22), (19, true, 22), (20, true, 22), (21, true, 22), (22, true, 5), (23, true, 22), (25, true, 27), (26, true, 22), (28, true, 22), (31, true, 22), (32, true, 27), (33, true, 5), (34, true, 71), (35, true, 22), (36, true, 22), (37, true, 22), (38, true, 22), (39, true, 534), (40, true, 66), (41, true, 473), (42, true, 5), (43, true, 1029), (44, true, 512), (45, true, 22), (47, true, 27), (49, true, 22), (50, true, 451), (53, true, 22), (54, true, 27), (55, true, 5), (56, true, 71), (57, true, 22), (58, true, 22), (59, true, 22), (60, true, 22), (61, true, 22), (63, true, 5), (64, true, 22), (66, true, 22), (68, true, 5), (69, true, 5), (70, true, 12), (71, true, 17), (72, true, 3), (73, true, 17), (75, true, 66), (76, true, 66), (77, true, 5), (78, true, 44), (79, true, 22), (82, true, 5), (83, true, 71), (84, true, 44), (85, true, 22), (88, true, 66), (91, true, 22), (92, true, 5), (93, true, 71), (94, true, 22), (95, true, 19), (96, true, 6), (97, true, 2), (98, true, 22), (100, true, 5), (101, true, 17), (102, true, 44), (103, true, 66), (104, true, 22), (105, true, 22), (106, true, 22), (107, true, 22), (108, true, 22), (109, true, 22), (110, true, 22), (111, true, 22), (112, true, 22), (113, true, 22), (114, true, 22), (115, true, 22), (116, true, 22), (117, true, 22), (118, true, 22), (119, true, 22), (120, true, 22), (121, true, 22), (122, true, 22), (123, true, 22), (124, true, 22), (125, true, 22), (126, true, 22), (127, true, 22), (128, true, 22), (129, true, 22), (130, true, 22), (131, true, 22), (132, true, 22), (133, true, 22), (134, true, 22), (135, true, 22), (136, true, 22), (137, true, 534), (138, true, 66), (139, true, 473), (140, true, 1029), (141, false, 512), (142, true, 132), (143, false, 473)])
    (bcert := [(1252, false, 22), (1253, false, 22), (1254, false, 22), (1256, false, 22), (1260, false, 22), (1261, false, 22), (1262, false, 22), (1268, false, 22), (1270, false, 22), (1284, false, 22), (1286, false, 22), (1288, false, 22), (1292, false, 22), (1294, false, 22), (1380, false, 22), (1381, false, 22), (1382, false, 22), (1384, false, 22), (1388, false, 22), (1389, false, 22), (1390, false, 22), (1396, false, 22), (1398, false, 22), (1412, false, 22), (1414, false, 22), (1416, false, 22), (1420, false, 22), (1422, false, 22), (1508, false, 22), (1509, false, 22), (1510, false, 22), (1512, false, 22), (1516, false, 22), (1517, false, 22), (1518, false, 22), (1524, false, 22), (1526, false, 22), (1540, false, 22), (1542, false, 22), (1544, false, 22), (1548, false, 22), (1550, false, 22)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
