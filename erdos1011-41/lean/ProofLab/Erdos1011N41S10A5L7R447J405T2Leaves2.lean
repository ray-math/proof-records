import ProofLab.Erdos1011N41S10A5L7R447J405T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t2_sparse2)
    (cert := [(30, true, 1), (33, true, 1), (34, true, 1), (81, true, 1), (101, false, 1), (102, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t2_sparse2)
    (cert := [(0, true, 401), (1, true, 120), (2, true, 161), (3, true, 120), (4, true, 401), (5, true, 192), (6, true, 29), (7, true, 401), (8, true, 48), (9, true, 341), (10, true, 240), (11, true, 60), (12, true, 120), (13, true, 120), (14, true, 60), (15, true, 60), (16, true, 60), (17, true, 22), (18, true, 38), (19, true, 60), (20, true, 60), (21, true, 60), (22, true, 60), (23, true, 192), (24, true, 38), (25, true, 22), (26, true, 22), (27, true, 38), (28, true, 60), (29, true, 60), (31, true, 240), (32, true, 240), (35, true, 192), (36, true, 809), (37, true, 120), (38, true, 120), (39, true, 120), (40, true, 180), (41, true, 180), (42, true, 180), (43, true, 180), (44, true, 19), (45, true, 221), (46, true, 101), (47, true, 192), (48, true, 101), (49, true, 101), (50, true, 101), (51, true, 101), (52, true, 48), (53, true, 48), (54, true, 96), (55, true, 192), (56, true, 101), (57, true, 101), (58, true, 47), (59, true, 54), (60, true, 9), (61, true, 92), (62, true, 192), (63, true, 192), (64, true, 192), (65, true, 192), (66, true, 101), (67, true, 144), (68, true, 48), (69, true, 16), (70, true, 85), (71, true, 192), (72, true, 72), (73, true, 48), (74, true, 401), (75, true, 401), (76, true, 401), (77, true, 401), (78, true, 401), (79, true, 401), (80, true, 209), (81, true, 401), (82, true, 240), (83, true, 262), (84, true, 101), (85, true, 101), (86, true, 101), (87, true, 101), (88, true, 101), (89, true, 101), (90, true, 101), (91, true, 101), (92, true, 101), (93, true, 101), (94, true, 101), (95, true, 161), (96, true, 101), (97, true, 101), (98, true, 60), (101, true, 480), (102, false, 809)])
    (bcert := [(1188, false, 101), (1190, false, 101), (1192, false, 101), (1196, false, 101), (1198, false, 101), (1204, false, 101), (1208, false, 101), (1316, false, 101), (1320, false, 101), (1332, false, 101), (1336, false, 101), (1444, false, 101), (1448, false, 101), (1460, false, 101), (1464, false, 101), (1572, false, 101), (1576, false, 101), (1588, false, 101), (1592, false, 101), (1636, false, 161), (1637, false, 161), (1638, false, 161), (1640, false, 161), (1641, false, 161), (1644, false, 161), (1645, false, 60), (1646, false, 161), (1652, false, 161), (1653, false, 161), (1654, false, 60), (1656, false, 161), (1657, false, 161), (1668, false, 161), (1670, false, 161), (1676, false, 161), (1678, false, 161), (1764, false, 161), (1765, false, 161), (1766, false, 60), (1768, false, 161), (1769, false, 161), (1772, false, 60), (1773, false, 60), (1774, false, 60), (1780, false, 161), (1781, false, 161), (1782, false, 60), (1784, false, 161), (1785, false, 161), (1892, false, 161), (1893, false, 161), (1894, false, 60), (1896, false, 161), (1897, false, 161), (1900, false, 60), (1901, false, 60), (1902, false, 60), (1908, false, 161), (1909, false, 161), (1910, false, 60), (1912, false, 161), (1913, false, 161), (2020, false, 161), (2021, false, 161), (2022, false, 60), (2024, false, 161), (2025, false, 161), (2028, false, 60), (2029, false, 60), (2030, false, 60), (2036, false, 161), (2037, false, 161), (2038, false, 60), (2040, false, 161)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
