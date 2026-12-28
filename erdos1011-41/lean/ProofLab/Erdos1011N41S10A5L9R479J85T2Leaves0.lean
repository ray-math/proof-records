import ProofLab.Erdos1011N41S10A5L9R479J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R479J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R479J85t2_sparse0)
    (cert := [(0, true, 40), (1, true, 40), (2, true, 40), (3, true, 40), (6, true, 40), (7, true, 40), (9, true, 18), (11, true, 40), (12, true, 40), (13, true, 40), (14, true, 40), (16, true, 40), (17, true, 40), (18, true, 40), (19, true, 40), (20, true, 40), (21, true, 10), (27, true, 22), (32, true, 120), (40, true, 22), (42, true, 40), (43, true, 10), (44, true, 22), (46, true, 40), (47, true, 10), (49, true, 22), (50, true, 22), (51, true, 18), (52, true, 4), (53, true, 18), (54, true, 40), (56, true, 14), (59, true, 10), (60, true, 40), (66, true, 10), (67, true, 40), (73, true, 22), (74, true, 3), (75, true, 40), (76, true, 40), (78, true, 40), (86, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R479J85t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R479J85t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R479J85t2_sparse0)
    (cert := [(0, true, 3), (4, true, 1), (5, true, 1), (8, true, 2), (10, true, 1), (15, true, 1), (16, true, 2), (20, true, 3), (21, true, 3), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (33, true, 2), (34, true, 1), (35, true, 14), (36, true, 2), (37, true, 1), (38, true, 1), (39, true, 1), (41, true, 2), (42, true, 2), (43, true, 1), (45, true, 2), (46, true, 2), (47, true, 1), (48, true, 2), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 2), (59, true, 1), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 1), (64, true, 1), (65, true, 5), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 1), (72, true, 1), (74, true, 1), (75, true, 2), (77, true, 1), (78, true, 1), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 1), (84, true, 1), (86, true, 2), (87, false, 15)])
    (bcert := [(1636, false, 2), (1637, false, 2), (1638, false, 2), (1640, false, 2), (1641, false, 2), (1644, false, 2), (1645, false, 2), (1646, false, 2), (1652, false, 2), (1653, false, 1), (1654, false, 2), (1656, false, 1), (1657, false, 1), (1700, false, 2), (1702, false, 2), (1708, false, 2), (1710, false, 2), (1716, false, 1), (1718, false, 1), (1764, false, 2), (1765, false, 2), (1766, false, 2), (1768, false, 2), (1769, false, 2), (1772, false, 2), (1773, false, 2), (1774, false, 2), (1780, false, 2), (1781, false, 1), (1782, false, 2), (1784, false, 1), (1785, false, 1), (1892, false, 2), (1894, false, 2), (1900, false, 2), (1902, false, 2), (1908, false, 1), (1910, false, 1), (1956, false, 2), (1958, false, 2), (1964, false, 2), (1966, false, 2), (1972, false, 1), (1974, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R479J85t2_sparse0_subset r hr


end ProofLab.Erdos1011N41
