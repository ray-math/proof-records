import ProofLab.Erdos1011SparseS10A6L7EdgeKeyR503J405T2R503J405T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R503J405t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 503 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 503 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R503J405t2_sparse1)
    (cert := [(0, true, 149), (1, true, 102), (2, true, 102), (3, true, 24), (4, true, 143), (5, true, 6), (6, true, 114), (7, true, 108), (8, true, 108), (9, true, 156), (10, true, 108), (11, true, 108), (12, true, 54), (13, true, 54), (14, true, 54), (15, true, 18), (16, true, 7), (17, true, 6), (18, true, 24), (19, true, 24), (20, true, 7), (21, true, 24), (22, true, 7), (23, true, 6), (24, true, 24), (25, true, 24), (26, true, 7), (27, true, 24), (28, true, 7), (29, true, 6), (30, true, 18), (31, true, 12), (32, true, 12), (34, true, 24), (39, true, 24), (42, true, 54), (43, true, 102), (44, true, 60), (45, true, 54), (46, true, 115), (47, true, 108), (48, true, 72), (49, true, 12), (50, true, 78), (51, true, 24), (52, true, 30), (53, true, 78), (54, true, 54), (55, true, 78), (56, true, 6), (57, true, 78), (58, true, 108), (59, true, 7), (60, true, 18), (61, true, 24), (62, true, 18), (63, true, 6), (64, true, 12), (65, true, 12), (66, true, 7), (67, true, 24), (68, true, 24), (69, true, 7), (70, true, 18), (71, true, 24), (72, true, 24), (73, true, 24), (74, true, 7), (75, true, 24), (76, true, 24), (77, true, 7), (78, true, 18), (79, true, 18), (80, true, 18), (81, true, 18), (82, true, 72), (83, true, 54), (84, true, 24), (85, true, 24), (86, true, 24), (87, true, 7), (88, true, 24), (89, true, 12), (90, true, 12), (91, true, 7), (92, true, 18), (93, true, 36), (94, true, 150), (95, true, 156), (96, true, 156), (97, true, 149), (98, true, 149), (99, true, 150), (100, true, 132), (101, true, 108), (102, true, 48), (103, true, 24), (104, true, 7), (105, true, 24), (106, true, 24), (107, true, 24), (108, true, 7), (109, true, 24), (110, true, 24), (111, true, 7), (112, true, 24), (113, true, 24), (114, true, 24), (115, true, 7), (116, true, 24), (117, true, 24), (118, true, 7), (119, true, 24), (120, true, 24), (121, true, 24), (122, true, 7), (123, true, 24), (124, true, 24), (125, true, 7), (126, true, 24), (127, true, 24), (128, true, 18), (129, true, 17), (130, true, 6), (131, true, 7), (134, false, 7), (136, false, 7), (137, true, 223)])
    (bcert := [(1132, false, 24), (1133, false, 24), (1134, false, 24), (1164, false, 24), (1166, false, 24), (1196, false, 24), (1198, false, 24), (1260, false, 24), (1261, false, 24), (1262, false, 24), (1388, false, 24), (1389, false, 24), (1390, false, 24), (1516, false, 24), (1517, false, 24), (1518, false, 24), (1636, false, 24), (1637, false, 24), (1638, false, 24), (1640, false, 24), (1641, false, 17), (1652, false, 24), (1653, false, 18), (1654, false, 24), (1656, false, 11), (1657, false, 11), (1668, false, 24), (1670, false, 24), (1672, false, 7), (1700, false, 24), (1702, false, 24), (1716, false, 6), (1718, false, 6), (1764, false, 24), (1765, false, 24), (1766, false, 24), (1768, false, 17), (1769, false, 17), (1780, false, 18), (1781, false, 18), (1782, false, 18), (1784, false, 11), (1785, false, 11), (1892, false, 24), (1893, false, 24), (1894, false, 24), (1896, false, 17), (1897, false, 17), (1908, false, 18), (1909, false, 18), (1910, false, 18), (1912, false, 11), (1913, false, 11), (2020, false, 24), (2021, false, 24), (2022, false, 24), (2024, false, 17), (2025, false, 17), (2036, false, 18), (2037, false, 18), (2038, false, 18), (2040, false, 11), (2041, false, 11)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R503J405t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R503J405t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 503 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 503 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R503J405t2_sparse1)
    (cert := [(9, true, 1), (33, true, 1), (40, true, 1), (41, true, 1), (133, false, 1), (136, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R503J405t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R503J405t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 503 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 503 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R503J405t2_sparse1)
    (cert := [(9, true, 1), (33, true, 1), (37, true, 1), (38, true, 1), (133, false, 1), (135, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R503J405t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R503J405t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 503 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 503 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R503J405t2_sparse1)
    (cert := [(9, true, 1), (33, true, 1), (35, true, 1), (36, true, 1), (133, false, 1), (134, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R503J405t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

