import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse5)
    (cert := [(1, true, 4), (2, true, 2), (3, true, 2), (5, true, 4), (6, true, 4), (7, true, 4), (10, true, 4), (12, true, 2), (13, true, 4), (14, true, 50), (18, true, 27), (19, true, 27), (20, true, 11), (21, true, 11), (22, true, 27), (44, true, 4), (45, true, 4), (48, true, 27), (50, true, 347), (53, true, 81), (55, true, 27), (57, true, 11), (58, true, 11), (59, true, 81), (61, true, 12), (62, true, 66), (63, true, 27), (64, true, 4), (68, true, 23), (69, true, 104), (70, true, 54), (93, true, 4), (94, true, 4), (95, true, 2), (96, true, 2), (97, true, 4), (98, true, 4), (99, true, 4), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 4), (105, true, 2), (106, true, 4), (107, true, 4), (116, true, 27), (124, true, 4), (174, true, 8), (176, true, 4), (177, false, 347)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse5)
    (cert := [(0, true, 4), (1, true, 2), (4, true, 3), (8, true, 2), (9, true, 1), (11, true, 3), (13, true, 2), (15, true, 13), (16, true, 25), (17, true, 33), (23, true, 1), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 1), (30, true, 1), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 1), (37, true, 1), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 1), (44, true, 11), (45, true, 11), (46, true, 9), (47, true, 10), (49, true, 1), (51, true, 9), (52, true, 7), (54, true, 2), (55, true, 58), (56, true, 2), (60, true, 1), (64, true, 2), (65, true, 1), (66, true, 1), (67, true, 1), (71, true, 1), (72, true, 1), (73, true, 23), (74, true, 1), (75, true, 1), (76, true, 1), (77, true, 1), (78, true, 2), (79, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 31), (84, true, 1), (85, true, 1), (86, true, 1), (87, true, 1), (88, true, 2), (89, true, 1), (90, true, 1), (91, true, 1), (92, true, 1), (108, true, 1), (109, true, 1), (110, true, 1), (111, true, 1), (112, true, 2), (113, true, 1), (114, true, 1), (115, true, 1), (117, true, 2), (118, true, 2), (119, true, 2), (120, true, 11), (121, true, 11), (122, true, 4), (123, true, 4), (125, true, 1), (126, true, 1), (127, true, 2), (128, true, 1), (129, true, 1), (130, true, 2), (131, true, 1), (132, true, 1), (133, true, 2), (134, true, 1), (135, true, 1), (136, true, 1), (137, true, 1), (138, true, 1), (139, true, 1), (140, true, 1), (141, true, 1), (142, true, 1), (143, true, 2), (144, true, 1), (145, true, 1), (146, true, 1), (147, true, 1), (148, true, 1), (149, true, 1), (150, true, 1), (151, true, 1), (152, true, 2), (153, true, 1), (154, true, 1), (155, true, 1), (156, true, 1), (157, true, 1), (158, true, 1), (159, true, 1), (160, true, 1), (161, true, 2), (162, true, 1), (163, true, 1), (164, true, 1), (165, true, 1), (166, true, 1), (167, true, 1), (168, true, 1), (169, false, 23), (170, true, 10), (171, true, 1), (172, true, 2), (173, true, 58), (174, true, 22), (175, false, 9), (176, true, 4), (177, true, 9), (178, false, 7), (179, false, 2), (180, false, 31)])
    (bcert := [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1260, false, 1), (1388, false, 1), (1516, false, 1), (1636, false, 1), (1637, false, 1), (1638, false, 1), (1640, false, 1), (1641, false, 1), (1644, false, 1), (1646, false, 1), (1652, false, 1), (1668, false, 1), (1700, false, 1), (1702, false, 1), (1708, false, 1), (1710, false, 1), (1764, false, 1), (1772, false, 1), (1780, false, 1), (1796, false, 1), (1892, false, 1), (1900, false, 1), (1908, false, 1), (1924, false, 1), (2020, false, 1), (2028, false, 1), (2036, false, 1), (2052, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse5_subset r hr


end ProofLab.Erdos1011N41
