import ProofLab.Erdos1011N41S10A5L9R477J85T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse1)
    (cert := [(0, true, 33515), (1, true, 3606), (3, true, 9041), (4, true, 33807), (5, true, 9196), (6, true, 26907), (7, true, 13059), (8, true, 33515), (9, true, 26907), (10, true, 19822), (11, true, 28726), (12, true, 17389), (13, true, 83668), (14, true, 21826), (15, true, 19530), (16, true, 31511), (17, true, 171421), (19, true, 2785), (20, true, 9765), (21, true, 4759), (22, true, 2296), (24, true, 3906), (26, true, 494), (27, true, 6883), (28, true, 4914), (30, true, 9765), (31, true, 5081), (32, true, 4437), (33, true, 292), (34, true, 9765), (36, true, 9685), (37, true, 92512), (38, true, 2141), (39, true, 54620), (40, true, 4437), (41, true, 292), (43, true, 19530), (44, true, 19822), (46, true, 9765), (47, true, 155), (49, true, 3906), (50, true, 751), (51, true, 459), (54, true, 4657), (55, true, 9765), (57, true, 3077), (59, true, 17636), (61, true, 11659), (62, true, 155), (64, true, 3906), (65, true, 2618), (66, true, 155), (68, true, 3906), (69, true, 7251), (70, true, 1569), (73, true, 3906), (76, true, 7812), (77, true, 15624), (79, true, 9765), (80, true, 2618), (81, true, 4914), (82, true, 9765), (83, true, 2755), (85, true, 13553), (87, true, 6224), (88, true, 9518), (89, true, 2463), (90, true, 2755), (91, true, 5081), (93, true, 9765), (94, true, 4467), (95, true, 4759), (96, true, 7055), (97, true, 4759), (99, true, 9765), (103, true, 14771), (104, true, 14524), (105, true, 9685), (106, true, 2296), (107, true, 4759), (108, true, 2296), (109, true, 4759), (110, true, 7055), (111, true, 4759), (112, true, 1953), (113, true, 7812), (115, true, 33807), (116, true, 25142), (117, true, 121268), (118, true, 19530), (119, true, 4759), (120, true, 2785), (121, true, 2296), (122, true, 4914), (123, true, 5081), (124, true, 4437), (125, true, 9685), (126, true, 4437), (127, true, 155), (128, true, 751), (129, true, 459), (130, true, 751), (131, true, 3077), (132, true, 155), (133, true, 2618), (134, true, 155), (135, true, 4914), (136, true, 2618), (137, true, 4914), (138, true, 2755), (139, true, 2463), (140, true, 2755), (141, true, 5081), (142, true, 4467), (143, true, 4759), (144, true, 7055), (145, true, 4759), (146, true, 9685), (147, true, 2296), (148, true, 4759), (149, true, 2296), (150, true, 4759), (151, true, 7055), (152, true, 4759), (153, true, 2296), (154, true, 2463), (155, true, 2141), (156, true, 2004), (157, true, 4759), (158, true, 2755), (159, true, 2326), (160, true, 292), (161, false, 92804), (162, false, 54620), (163, true, 19530), (164, true, 19822)])
    (bcert := [(1126, false, 2463), (1134, false, 2463), (1142, false, 2463), (1156, false, 2296), (1157, false, 2296), (1160, false, 2296), (1161, false, 2004), (1164, false, 2296), (1190, false, 2463), (1198, false, 2463), (1254, false, 2463), (1262, false, 2463), (1284, false, 2296), (1288, false, 292), (1292, false, 2296), (1382, false, 2463), (1390, false, 2463), (1412, false, 2296), (1420, false, 2296), (1446, false, 322), (1454, false, 322), (1636, false, 4759), (1637, false, 4759), (1638, false, 2463), (1640, false, 4759), (1641, false, 4759), (1644, false, 4759), (1645, false, 2141), (1646, false, 2463), (1652, false, 4759), (1653, false, 4759), (1656, false, 4759), (1657, false, 4759), (1668, false, 2296), (1676, false, 2296), (1700, false, 4759), (1708, false, 2141), (1764, false, 4759), (1766, false, 2463), (1772, false, 4759), (1774, false, 2463), (1796, false, 2296), (1804, false, 2296), (1892, false, 4759), (1894, false, 2463), (1900, false, 4759), (1902, false, 2463), (1924, false, 2296), (1932, false, 2296)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse1)
    (cert := [(1, true, 24), (2, true, 24), (4, true, 24), (8, true, 24), (9, true, 24), (10, true, 24), (12, true, 24), (13, true, 24), (15, true, 24), (17, true, 48), (18, true, 36), (20, true, 5), (23, true, 24), (25, true, 36), (29, true, 5), (35, true, 5), (37, true, 24), (42, true, 288), (45, true, 5), (48, true, 60), (52, true, 24), (53, true, 12), (54, true, 24), (56, true, 5), (58, true, 11), (59, true, 6), (60, true, 24), (61, true, 24), (63, true, 60), (67, true, 60), (69, true, 24), (70, true, 24), (71, true, 12), (72, true, 24), (73, true, 12), (74, true, 24), (75, true, 120), (78, true, 5), (82, true, 5), (84, true, 3), (86, true, 24), (87, true, 19), (88, true, 19), (92, true, 5), (98, true, 5), (100, true, 14), (101, true, 8), (102, true, 19), (104, true, 24), (112, true, 5), (114, true, 25), (116, true, 24), (117, true, 12), (118, true, 24), (161, false, 24), (163, false, 288)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse1_subset r hr


end ProofLab.Erdos1011N41
