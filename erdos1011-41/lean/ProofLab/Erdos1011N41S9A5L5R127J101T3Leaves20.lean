import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse20)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (16, true, 4), (25, true, 4), (30, true, 4), (35, true, 18), (36, true, 126), (37, true, 126), (38, true, 108), (39, true, 22), (51, true, 18), (52, true, 18), (54, true, 18), (55, true, 18), (56, true, 4), (62, true, 4), (68, true, 4), (70, true, 4), (71, true, 4), (72, true, 18), (80, true, 18), (81, true, 4), (82, true, 18), (89, true, 18), (93, true, 4), (95, true, 4), (96, true, 22), (102, true, 4), (103, true, 4), (104, true, 22), (109, true, 2), (110, true, 2), (111, true, 6), (112, true, 16), (114, true, 22), (118, true, 4), (119, true, 5), (120, true, 18), (122, true, 104), (123, true, 126), (124, true, 126), (125, true, 18), (147, true, 266), (149, true, 36), (150, false, 112), (152, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse20)
    (cert := [(0, true, 10386), (3, true, 11160), (6, true, 8892), (9, true, 1134), (10, true, 360), (11, true, 2268), (12, true, 1134), (13, true, 360), (14, true, 360), (15, true, 1908), (17, true, 1724), (18, true, 1134), (19, true, 360), (20, true, 2268), (21, true, 3879), (22, true, 3879), (23, true, 360), (24, true, 3879), (25, true, 1724), (26, true, 360), (27, true, 1494), (28, true, 360), (29, true, 1134), (30, true, 1724), (31, true, 360), (32, true, 1494), (33, true, 360), (34, true, 1134), (35, true, 7758), (36, true, 46548), (38, true, 38790), (39, true, 9482), (40, true, 360), (41, true, 36), (42, true, 1458), (43, true, 360), (44, true, 8892), (45, true, 8892), (46, true, 46548), (47, true, 954), (48, true, 180), (49, true, 3879), (50, true, 3879), (52, true, 4905), (53, true, 3879), (56, true, 1724), (57, true, 360), (58, true, 1494), (59, true, 360), (60, true, 1134), (61, true, 1724), (63, true, 360), (64, true, 1494), (65, true, 360), (66, true, 1134), (67, true, 1724), (69, true, 1724), (71, true, 1724), (72, true, 7758), (73, true, 360), (74, true, 288), (75, true, 1206), (76, true, 360), (77, true, 1134), (78, true, 6507), (79, true, 5130), (81, true, 1724), (83, true, 1008), (84, true, 10629), (85, true, 360), (86, true, 1377), (87, true, 6147), (88, true, 234), (89, true, 5373), (90, true, 5373), (91, true, 891), (92, true, 7758), (94, true, 1724), (95, true, 1724), (96, true, 9482), (97, true, 360), (98, true, 1494), (99, true, 360), (100, true, 1134), (101, true, 1724), (103, true, 1724), (104, true, 9482), (105, true, 360), (106, true, 1494), (107, true, 360), (108, true, 1134), (110, true, 1724), (111, true, 862), (112, true, 2586), (113, true, 6034), (114, true, 9482), (115, true, 360), (116, true, 1724), (117, true, 2155), (120, true, 10386), (121, true, 10386), (122, true, 50310), (123, true, 48586), (124, true, 50310), (125, true, 7758), (126, true, 360), (127, true, 1134), (128, true, 1134), (129, true, 1134), (130, true, 1134), (131, true, 1134), (132, true, 1134), (133, true, 1134), (134, true, 1134), (135, true, 1134), (136, true, 1134), (137, true, 1134), (138, true, 1134), (139, true, 1134), (140, true, 1134), (141, true, 1134), (142, true, 1134), (143, true, 1134), (144, true, 1134), (145, true, 1134), (146, true, 1134), (147, true, 52582), (148, false, 360), (149, true, 4905), (150, false, 40514), (151, true, 64332)])
    (bcert := [(1252, false, 1134), (1253, false, 1134), (1254, false, 1134), (1256, false, 1134), (1260, false, 1134), (1262, false, 1134), (1268, false, 1134), (1270, false, 1134), (1284, false, 1134), (1288, false, 1134), (1316, false, 1134), (1320, false, 1134), (1348, false, 1134), (1352, false, 1134), (1380, false, 1134), (1381, false, 1134), (1382, false, 1134), (1384, false, 1134), (1388, false, 1134), (1390, false, 1134), (1396, false, 1134), (1398, false, 1134), (1412, false, 1134), (1416, false, 1134), (1444, false, 1134), (1448, false, 1134), (1476, false, 1134), (1480, false, 1134), (1508, false, 1134), (1509, false, 1134), (1510, false, 1134), (1512, false, 1134), (1516, false, 1134), (1518, false, 1134), (1524, false, 1134), (1526, false, 1134), (1540, false, 1134), (1544, false, 1134), (1572, false, 1134), (1576, false, 1134), (1604, false, 1134), (1608, false, 1134)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
