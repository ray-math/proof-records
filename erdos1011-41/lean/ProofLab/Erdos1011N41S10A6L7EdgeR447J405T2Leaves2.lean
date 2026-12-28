import ProofLab.Erdos1011N41S10A6L7EdgeR447J405T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R447J405t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse2)
    (cert := [(0, true, 1924), (1, true, 96), (4, true, 1932), (7, true, 1244), (8, true, 1924), (9, true, 1332), (10, true, 1340), (13, true, 1332), (14, true, 666), (15, true, 1332), (16, true, 1332), (17, true, 2257), (18, true, 1340), (19, true, 1340), (20, true, 8), (21, true, 592), (22, true, 666), (23, true, 666), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 592), (29, true, 8), (30, true, 592), (31, true, 108), (32, true, 492), (33, true, 444), (34, true, 148), (35, true, 8), (36, true, 8), (37, true, 8), (38, true, 8), (39, true, 592), (40, true, 8), (41, true, 592), (42, true, 600), (43, true, 444), (44, true, 148), (45, true, 8), (46, true, 8), (47, true, 8), (49, true, 8), (50, true, 296), (51, true, 296), (52, true, 8), (53, true, 592), (54, true, 600), (55, true, 592), (56, true, 325), (57, true, 8), (58, true, 666), (59, true, 666), (60, true, 666), (61, true, 8), (65, true, 8), (66, true, 8), (67, true, 740), (68, true, 1258), (70, true, 8), (71, true, 1340), (72, true, 1636), (73, true, 740), (74, true, 1258), (77, true, 518), (78, true, 518), (79, true, 296), (80, true, 8), (82, true, 8), (83, true, 8), (84, true, 8), (85, true, 8), (88, true, 8), (89, true, 8), (90, true, 8), (91, true, 8), (96, true, 1332), (98, true, 8), (99, true, 8), (100, true, 8), (103, true, 8), (105, true, 666), (106, true, 333), (107, true, 333), (109, true, 666), (110, true, 1932), (111, true, 1924), (112, true, 1924), (113, true, 1932), (114, true, 1932), (115, true, 1924), (116, true, 1924), (117, true, 1332), (118, true, 592), (119, true, 8), (120, true, 8), (121, true, 8), (122, true, 8), (123, true, 8), (124, true, 8), (125, true, 8), (126, true, 8), (127, true, 8), (128, true, 8), (129, true, 8), (130, true, 8), (131, true, 8), (132, true, 8), (133, true, 8), (134, true, 8), (135, true, 8), (136, true, 8), (137, true, 8), (138, true, 8), (139, true, 592), (140, true, 592), (141, true, 8), (143, false, 325), (148, true, 2984)])
    (bcert := [(1636, false, 592), (1637, false, 592), (1638, false, 592), (1640, false, 592), (1641, false, 592), (1644, false, 592), (1645, false, 584), (1646, false, 592), (1652, false, 592), (1653, false, 592), (1654, false, 584), (1656, false, 592), (1657, false, 592), (1668, false, 592), (1670, false, 592), (1676, false, 592), (1678, false, 592), (1764, false, 592), (1765, false, 592), (1766, false, 592), (1768, false, 592), (1769, false, 592), (1772, false, 592), (1773, false, 584), (1774, false, 592), (1780, false, 592), (1781, false, 592), (1782, false, 584), (1784, false, 592), (1785, false, 592), (1892, false, 592), (1893, false, 592), (1894, false, 592), (1896, false, 592), (1897, false, 592), (1900, false, 592), (1901, false, 584), (1902, false, 592), (1908, false, 592), (1909, false, 592), (1910, false, 584), (1912, false, 592), (1913, false, 592), (2020, false, 592), (2021, false, 592), (2022, false, 592), (2024, false, 592), (2025, false, 592), (2028, false, 592), (2029, false, 584), (2030, false, 592), (2036, false, 592), (2037, false, 592), (2038, false, 584), (2040, false, 592), (2041, false, 592)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R447J405t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse2)
    (cert := [(2, true, 22), (3, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 20), (10, true, 22), (11, true, 22), (12, true, 22), (13, true, 22), (15, true, 22), (16, true, 22), (17, true, 22), (18, true, 22), (19, true, 22), (22, true, 11), (23, true, 11), (48, true, 2), (58, true, 11), (59, true, 11), (60, true, 11), (62, true, 22), (63, true, 22), (64, true, 11), (67, true, 11), (68, true, 11), (69, true, 11), (73, true, 11), (74, true, 11), (75, true, 11), (76, true, 22), (81, true, 2), (86, true, 2), (87, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 18), (97, true, 6), (101, true, 2), (102, true, 2), (104, true, 16), (105, true, 8), (108, true, 2), (109, true, 9), (110, true, 22), (111, true, 22), (112, true, 22), (146, false, 2), (147, true, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
