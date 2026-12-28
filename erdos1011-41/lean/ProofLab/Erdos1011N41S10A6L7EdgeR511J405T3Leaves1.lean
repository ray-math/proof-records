import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t3_sparse1)
    (cert := [(0, true, 1350), (4, true, 1770), (5, true, 2045), (6, true, 2820), (8, true, 2520), (10, true, 2820), (11, true, 2520), (12, true, 2520), (13, true, 3120), (14, true, 2820), (15, true, 2820), (16, true, 150), (17, true, 150), (18, true, 300), (19, true, 300), (20, true, 150), (21, true, 150), (22, true, 300), (23, true, 300), (24, true, 450), (25, true, 450), (26, true, 300), (27, true, 150), (28, true, 120), (29, true, 180), (30, true, 300), (31, true, 150), (32, true, 150), (33, true, 300), (34, true, 300), (35, true, 450), (36, true, 450), (37, true, 300), (38, true, 150), (39, true, 300), (40, true, 25), (43, true, 300), (44, true, 150), (45, true, 150), (46, true, 300), (47, true, 300), (48, true, 180), (49, true, 270), (50, true, 450), (51, true, 300), (52, true, 2795), (53, true, 2520), (55, true, 2820), (56, true, 2520), (57, true, 2520), (59, true, 2520), (60, true, 2520), (63, true, 2520), (64, true, 150), (66, true, 942), (67, true, 300), (68, true, 450), (69, true, 678), (70, true, 150), (71, true, 2520), (72, true, 1014), (73, true, 828), (74, true, 678), (75, true, 2520), (76, true, 528), (77, true, 36), (78, true, 2334), (79, true, 678), (81, true, 150), (83, true, 25), (84, true, 150), (85, true, 150), (86, true, 150), (87, true, 150), (88, true, 150), (89, true, 300), (90, true, 60), (91, true, 240), (92, true, 150), (93, true, 150), (95, true, 25), (96, true, 150), (97, true, 150), (98, true, 150), (99, true, 150), (100, true, 150), (101, true, 300), (102, true, 300), (103, true, 150), (104, true, 25), (106, true, 25), (107, true, 150), (109, true, 25), (111, true, 2545), (112, true, 150), (113, true, 25), (114, true, 150), (115, true, 150), (116, true, 150), (117, true, 150), (118, true, 300), (119, true, 210), (120, true, 90), (121, true, 150), (122, true, 25), (125, true, 25), (126, true, 1235), (127, true, 775), (128, true, 3095), (129, true, 3120), (130, true, 3120), (131, true, 3120), (132, true, 2820), (133, true, 2820), (134, true, 2520), (135, true, 150), (136, true, 150), (137, true, 150), (138, true, 150), (139, true, 150), (140, true, 150), (141, true, 150), (142, true, 150), (143, true, 300), (144, true, 300), (145, true, 150), (146, true, 150), (147, true, 150), (148, true, 150), (149, true, 150), (150, true, 150), (151, true, 150), (152, true, 300), (153, true, 300), (154, true, 150), (155, true, 150), (156, true, 150), (157, true, 150), (158, true, 150), (159, true, 150), (160, true, 150), (161, true, 300), (162, true, 300), (163, true, 150), (164, true, 150), (165, true, 150), (166, true, 150), (167, true, 150), (168, true, 2795), (170, true, 2820)])
    (bcert := [(1636, false, 150), (1637, false, 150), (1638, false, 150), (1640, false, 150), (1641, false, 150), (1644, false, 150), (1646, false, 150), (1652, false, 150), (1668, false, 150), (1700, false, 150), (1716, false, 150), (1764, false, 150), (1765, false, 150), (1766, false, 150), (1768, false, 150), (1769, false, 150), (1892, false, 150), (1893, false, 150), (1894, false, 150), (1896, false, 150), (1897, false, 150), (2020, false, 150), (2021, false, 150), (2022, false, 150), (2024, false, 150), (2025, false, 150)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t3_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t3_sparse1)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (14, true, 10), (15, true, 10), (41, true, 10), (42, true, 10), (52, true, 10), (53, true, 10), (54, true, 50), (56, true, 10), (57, true, 8), (58, true, 2), (59, true, 10), (60, true, 4), (61, true, 2), (62, true, 4), (63, true, 10), (65, true, 4), (67, true, 10), (68, true, 4), (71, true, 10), (72, true, 10), (75, true, 10), (77, true, 6), (80, true, 4), (82, true, 10), (94, true, 10), (105, true, 10), (106, true, 10), (108, true, 10), (110, true, 20), (113, true, 10), (123, true, 10), (124, true, 5), (130, true, 10), (133, true, 10), (134, true, 10), (168, true, 10), (169, true, 10), (171, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t3_sparse1_subset r hr


end ProofLab.Erdos1011N41
