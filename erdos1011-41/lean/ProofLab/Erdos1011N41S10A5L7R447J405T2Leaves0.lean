import ProofLab.Erdos1011N41S10A5L7R447J405T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t2_sparse0)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (19, true, 1), (20, true, 1), (29, true, 2), (34, true, 1), (35, true, 7), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 2), (50, true, 2), (59, true, 2), (60, true, 2), (69, true, 1), (70, true, 1), (71, true, 2), (73, true, 2), (76, true, 2), (78, true, 1), (79, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (89, true, 2), (93, true, 3), (94, true, 2), (113, false, 1), (116, false, 2), (117, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t2_sparse0)
    (cert := [(0, true, 444), (1, true, 306), (4, true, 138), (6, true, 444), (8, true, 96), (9, true, 444), (10, true, 306), (11, true, 402), (14, true, 306), (15, true, 153), (16, true, 306), (17, true, 306), (18, true, 42), (19, true, 153), (20, true, 153), (21, true, 42), (22, true, 42), (23, true, 42), (24, true, 42), (25, true, 42), (26, true, 42), (27, true, 42), (28, true, 42), (29, true, 119), (30, true, 42), (31, true, 42), (32, true, 42), (33, true, 42), (36, true, 306), (37, true, 153), (38, true, 153), (39, true, 153), (40, true, 84), (42, true, 375), (43, true, 195), (44, true, 195), (45, true, 69), (47, true, 111), (48, true, 195), (49, true, 96), (51, true, 119), (52, true, 96), (53, true, 96), (54, true, 54), (55, true, 42), (56, true, 24), (57, true, 72), (58, true, 119), (61, true, 34), (62, true, 85), (63, true, 96), (64, true, 96), (65, true, 24), (66, true, 72), (67, true, 90), (68, true, 6), (69, true, 119), (72, true, 119), (74, true, 119), (75, true, 17), (76, true, 102), (77, true, 96), (78, true, 68), (79, true, 51), (80, true, 96), (82, true, 119), (84, true, 119), (85, true, 34), (86, true, 306), (87, true, 444), (88, true, 444), (89, true, 444), (90, true, 325), (91, true, 444), (92, true, 444), (93, true, 444), (94, true, 306), (95, true, 234), (96, true, 96), (97, true, 96), (98, true, 96), (99, true, 96), (100, true, 96), (101, true, 96), (102, true, 96), (103, true, 96), (104, true, 96), (105, true, 96), (106, true, 96), (107, true, 138), (108, true, 96), (109, true, 96), (110, true, 42), (116, false, 119), (117, true, 306)])
    (bcert := [(1188, false, 96), (1190, false, 96), (1192, false, 96), (1196, false, 96), (1198, false, 96), (1204, false, 96), (1208, false, 96), (1316, false, 96), (1320, false, 96), (1332, false, 96), (1336, false, 96), (1444, false, 96), (1448, false, 96), (1460, false, 96), (1464, false, 96), (1572, false, 96), (1576, false, 96), (1588, false, 96), (1592, false, 96), (1636, false, 138), (1637, false, 138), (1638, false, 138), (1640, false, 138), (1641, false, 138), (1644, false, 138), (1645, false, 42), (1646, false, 138), (1652, false, 138), (1653, false, 138), (1654, false, 42), (1656, false, 138), (1657, false, 138), (1668, false, 138), (1670, false, 138), (1676, false, 138), (1678, false, 138), (1764, false, 138), (1765, false, 138), (1766, false, 42), (1768, false, 138), (1769, false, 138), (1772, false, 42), (1773, false, 42), (1774, false, 42), (1780, false, 138), (1781, false, 138), (1782, false, 42), (1784, false, 138), (1785, false, 138), (1892, false, 138), (1893, false, 138), (1894, false, 42), (1896, false, 138), (1897, false, 138), (1900, false, 42), (1901, false, 42), (1902, false, 42), (1908, false, 138), (1909, false, 138), (1910, false, 42), (1912, false, 138), (1913, false, 138), (2020, false, 138), (2021, false, 138), (2022, false, 42), (2024, false, 138), (2025, false, 138), (2028, false, 42), (2029, false, 42), (2030, false, 42), (2036, false, 138), (2037, false, 138), (2038, false, 42), (2040, false, 138)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
