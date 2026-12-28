import ProofLab.Erdos1011N41S9A5L5R125J101T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse8)
    (cert := [(0, true, 120), (1, true, 112), (3, true, 120), (4, true, 56), (5, true, 112), (6, true, 8), (8, true, 8), (9, true, 8), (11, true, 8), (13, true, 8), (15, true, 8), (17, true, 110), (18, true, 110), (23, true, 8), (25, true, 8), (29, true, 8), (31, true, 8), (36, true, 112), (44, true, 8), (46, true, 112), (49, true, 110), (50, true, 36), (51, true, 64), (52, true, 10), (54, true, 56), (55, true, 112), (57, true, 8), (59, true, 8), (63, true, 8), (65, true, 8), (70, true, 112), (75, true, 8), (77, true, 8), (79, true, 10), (80, true, 10), (81, true, 90), (83, true, 120), (85, true, 64), (86, true, 38), (88, true, 110), (89, true, 84), (90, true, 18), (91, true, 120), (98, true, 112), (102, true, 8), (104, true, 8), (108, true, 112), (111, true, 8), (113, true, 8), (117, true, 112), (118, true, 80), (119, true, 32), (121, true, 112), (124, true, 55), (125, true, 1), (126, true, 128), (127, true, 128), (128, true, 120), (129, true, 120), (130, true, 128), (133, true, 8), (134, true, 8), (135, true, 8), (136, true, 8), (137, true, 8), (138, true, 8), (139, true, 8), (140, true, 8), (141, true, 8), (142, true, 8), (143, true, 8), (144, true, 8), (145, true, 8), (146, true, 8), (147, true, 8), (148, true, 8), (149, true, 8), (150, true, 8), (151, true, 8), (152, true, 8), (153, true, 8), (154, true, 8), (155, true, 8), (156, true, 8), (157, true, 8), (158, true, 8), (160, false, 8), (163, true, 168), (164, true, 112)])
    (bcert := [(1252, false, 8), (1253, false, 8), (1256, false, 8), (1260, false, 8), (1268, false, 8), (1272, false, 8), (1284, false, 8), (1285, false, 8), (1316, false, 8), (1317, false, 8), (1348, false, 8), (1349, false, 8), (1380, false, 8), (1381, false, 8), (1384, false, 8), (1388, false, 8), (1396, false, 8), (1400, false, 8), (1412, false, 8), (1413, false, 8), (1444, false, 8), (1445, false, 8), (1476, false, 8), (1477, false, 8), (1508, false, 8), (1509, false, 8), (1512, false, 8), (1516, false, 8), (1524, false, 8), (1528, false, 8), (1540, false, 8), (1541, false, 8), (1572, false, 8), (1573, false, 8), (1604, false, 8), (1605, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse8)
    (cert := [(0, true, 728), (2, true, 870), (3, true, 5800), (7, true, 90), (10, true, 90), (12, true, 232), (14, true, 90), (16, true, 90), (17, true, 870), (19, true, 870), (20, true, 232), (21, true, 90), (22, true, 90), (24, true, 90), (26, true, 232), (27, true, 90), (28, true, 90), (30, true, 90), (32, true, 232), (33, true, 232), (34, true, 232), (35, true, 1102), (37, true, 60), (38, true, 30), (39, true, 5800), (40, true, 5800), (41, true, 3730), (42, true, 5800), (43, true, 5800), (45, true, 4930), (47, true, 90), (48, true, 870), (50, true, 870), (53, true, 232), (54, true, 90), (56, true, 90), (58, true, 90), (60, true, 232), (61, true, 90), (62, true, 90), (64, true, 90), (66, true, 232), (67, true, 232), (68, true, 232), (69, true, 174), (70, true, 406), (71, true, 522), (72, true, 30), (73, true, 60), (74, true, 90), (76, true, 90), (78, true, 232), (80, true, 870), (82, true, 90), (84, true, 960), (85, true, 90), (86, true, 690), (87, true, 870), (89, true, 90), (91, true, 420), (92, true, 960), (93, true, 270), (94, true, 232), (95, true, 174), (96, true, 58), (97, true, 232), (99, true, 1102), (100, true, 90), (101, true, 90), (103, true, 90), (105, true, 232), (106, true, 232), (107, true, 232), (108, true, 1102), (109, true, 90), (110, true, 90), (112, true, 90), (114, true, 58), (115, true, 174), (116, true, 638), (117, true, 464), (118, true, 464), (119, true, 638), (120, true, 1102), (122, true, 90), (123, true, 232), (124, true, 203), (126, true, 960), (127, true, 960), (128, true, 5890), (129, true, 5890), (130, true, 5890), (131, true, 870), (132, true, 90), (159, false, 90), (160, false, 90), (161, false, 4930), (162, true, 26930)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
