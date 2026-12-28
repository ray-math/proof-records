import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse2)
    (cert := [(2, true, 45), (3, true, 105), (4, true, 180), (5, true, 120), (6, true, 60), (7, true, 1145), (15, true, 15), (17, true, 15), (19, true, 15), (21, true, 655), (22, true, 655), (24, true, 655), (25, true, 490), (26, true, 505), (28, true, 15), (30, true, 15), (31, true, 165), (32, true, 180), (33, true, 165), (34, true, 165), (35, true, 165), (36, true, 180), (37, true, 180), (38, true, 110), (40, true, 15), (42, true, 655), (43, true, 8350), (45, true, 655), (48, true, 3125), (49, true, 340), (52, true, 15), (56, true, 15), (58, true, 1310), (60, true, 15), (62, true, 1202), (63, true, 712), (64, true, 51), (66, true, 634), (67, true, 1331), (68, true, 1202), (69, true, 1382), (71, true, 712), (72, true, 418), (73, true, 1965), (74, true, 1325), (76, true, 1310), (78, true, 15), (81, true, 1310), (83, true, 15), (85, true, 180), (86, true, 180), (88, true, 180), (89, true, 520), (90, true, 70), (91, true, 180), (93, true, 1310), (95, true, 2620), (96, true, 165), (97, true, 385), (98, true, 105), (99, true, 15), (101, true, 655), (104, true, 655), (110, true, 165), (111, true, 15), (135, false, 15), (137, false, 340), (138, false, 3780), (139, false, 8350)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse2)
    (cert := [(0, true, 282), (1, true, 504), (4, true, 258), (5, true, 480), (6, true, 480), (7, true, 48), (8, true, 504), (9, true, 60), (10, true, 2227), (11, true, 60), (12, true, 2034), (13, true, 480), (14, true, 444), (15, true, 24), (16, true, 444), (17, true, 24), (18, true, 444), (19, true, 12), (20, true, 12), (21, true, 60), (22, true, 60), (23, true, 36), (24, true, 60), (26, true, 36), (27, true, 222), (29, true, 222), (32, true, 26), (35, true, 5), (39, true, 222), (41, true, 258), (42, true, 60), (44, true, 29), (45, true, 60), (46, true, 222), (47, true, 4411), (48, true, 379), (49, true, 2191), (50, true, 36), (51, true, 186), (53, true, 24), (54, true, 1998), (55, true, 222), (57, true, 24), (58, true, 31), (59, true, 222), (61, true, 24), (62, true, 144), (65, true, 144), (70, true, 78), (71, true, 42), (73, true, 144), (74, true, 120), (75, true, 31), (77, true, 222), (79, true, 24), (80, true, 31), (82, true, 222), (84, true, 24), (87, true, 31), (92, true, 31), (94, true, 115), (97, true, 229), (100, true, 24), (102, true, 7), (103, true, 18), (104, true, 7), (105, true, 17), (106, true, 60), (107, true, 60), (108, true, 282), (109, true, 282), (110, true, 36), (112, true, 222), (113, true, 222), (114, true, 222), (115, true, 222), (116, true, 222), (117, true, 24), (118, true, 222), (119, true, 24), (120, true, 222), (121, true, 24), (122, true, 222), (123, true, 24), (124, true, 222), (125, true, 24), (126, true, 222), (127, true, 24), (128, true, 24), (129, true, 198), (130, true, 24), (131, true, 198), (132, true, 24), (133, true, 4597), (134, true, 258), (135, false, 36), (137, false, 2191), (138, false, 439), (139, true, 29), (140, false, 1998)])
    (bcert := [(1252, false, 222), (1253, false, 222), (1254, false, 222), (1256, false, 222), (1257, false, 198), (1260, false, 222), (1261, false, 198), (1262, false, 222), (1268, false, 222), (1270, false, 24), (1284, false, 222), (1286, false, 24), (1288, false, 24), (1292, false, 24), (1294, false, 24), (1300, false, 198), (1316, false, 222), (1318, false, 24), (1320, false, 24), (1324, false, 24), (1326, false, 24), (1332, false, 198), (1348, false, 222), (1350, false, 24), (1352, false, 24), (1356, false, 24), (1358, false, 24), (1364, false, 198), (1380, false, 222), (1381, false, 222), (1382, false, 222), (1384, false, 222), (1385, false, 198), (1388, false, 222), (1389, false, 222), (1390, false, 222), (1396, false, 222), (1412, false, 222), (1416, false, 24), (1428, false, 198), (1444, false, 222), (1448, false, 24), (1460, false, 198), (1476, false, 222), (1480, false, 24), (1492, false, 198), (1508, false, 222), (1509, false, 222), (1510, false, 198), (1512, false, 222), (1513, false, 198), (1516, false, 198), (1517, false, 198), (1518, false, 198), (1524, false, 222), (1540, false, 222), (1544, false, 24), (1556, false, 198), (1572, false, 222), (1576, false, 24), (1588, false, 198), (1604, false, 222), (1608, false, 24), (1620, false, 198)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
