import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T2Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse16)
    (cert := [(1, true, 2), (3, true, 2), (5, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 26), (28, true, 2), (34, true, 28), (36, true, 138), (38, true, 28), (41, true, 28), (42, true, 26), (43, true, 28), (44, true, 26), (45, true, 28), (46, true, 28), (47, true, 28), (48, true, 39), (49, true, 41), (50, true, 13), (51, true, 13), (53, true, 28), (54, true, 28), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (99, true, 14), (107, true, 2), (145, true, 2), (152, false, 166)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse16_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse16)
    (cert := [(0, true, 4), (2, true, 4), (4, true, 4), (6, true, 3), (8, true, 4), (10, true, 1), (13, true, 4), (14, true, 54), (15, true, 42), (16, true, 3), (17, true, 1), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 1), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 1), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 1), (34, true, 17), (35, true, 2), (37, true, 2), (39, true, 16), (40, true, 15), (47, true, 96), (52, true, 1), (55, true, 2), (56, true, 1), (57, true, 1), (58, true, 2), (59, true, 53), (60, true, 3), (61, true, 1), (62, true, 3), (63, true, 3), (64, true, 1), (65, true, 3), (66, true, 1), (67, true, 1), (68, true, 41), (69, true, 3), (70, true, 1), (71, true, 3), (72, true, 3), (73, true, 1), (74, true, 3), (75, true, 1), (76, true, 1), (91, true, 1), (92, true, 3), (93, true, 1), (94, true, 3), (95, true, 3), (96, true, 1), (97, true, 3), (98, true, 1), (100, true, 3), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 4), (105, true, 3), (106, true, 3), (108, true, 1), (109, true, 1), (110, true, 2), (111, true, 1), (112, true, 1), (113, true, 1), (114, true, 3), (115, true, 1), (116, true, 3), (117, true, 3), (118, true, 1), (119, true, 3), (120, true, 1), (121, true, 1), (122, true, 1), (123, true, 3), (124, true, 1), (125, true, 3), (126, true, 3), (127, true, 1), (128, true, 3), (129, true, 1), (130, true, 1), (131, true, 1), (132, true, 3), (133, true, 1), (134, true, 3), (135, true, 3), (136, true, 1), (137, true, 3), (138, true, 1), (139, true, 1), (140, true, 1), (141, true, 1), (142, true, 1), (143, true, 2), (144, false, 42), (146, true, 1), (147, true, 2), (148, true, 16), (149, false, 2), (150, true, 96), (151, true, 17), (152, true, 2), (153, false, 15), (154, false, 54)])
    (bcert := [(1636, false, 1), (1637, false, 1), (1638, false, 1), (1640, false, 1), (1641, false, 1), (1644, false, 1), (1646, false, 1), (1652, false, 1), (1668, false, 1), (1670, false, 1), (1676, false, 1), (1678, false, 1), (1700, false, 1), (1764, false, 1), (1765, false, 1), (1768, false, 1), (1769, false, 1), (1892, false, 1), (1893, false, 1), (1896, false, 1), (1897, false, 1), (2020, false, 1), (2021, false, 1), (2024, false, 1), (2025, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse16_subset r hr


end ProofLab.Erdos1011N41
