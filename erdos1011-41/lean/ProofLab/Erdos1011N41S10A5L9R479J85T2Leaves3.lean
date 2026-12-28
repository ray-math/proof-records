import ProofLab.Erdos1011N41S10A5L9R479J85T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R479J85t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R479J85t2_sparse3)
    (cert := [(0, true, 45), (1, true, 12), (2, true, 12), (3, true, 40), (4, true, 11), (5, true, 20), (6, true, 45), (7, true, 30), (8, true, 37), (9, true, 25), (10, true, 43), (11, true, 30), (12, true, 45), (13, true, 32), (14, true, 30), (15, true, 8), (16, true, 2), (17, true, 5), (18, true, 2), (19, true, 12), (20, true, 2), (21, true, 6), (22, true, 13), (23, true, 8), (24, true, 43), (25, true, 38), (26, true, 2), (27, true, 15), (28, true, 5), (29, true, 5), (30, true, 2), (31, true, 12), (32, true, 21), (33, true, 32), (34, true, 7), (35, true, 12), (36, true, 37), (37, true, 23), (38, true, 6), (39, true, 2), (40, true, 6), (41, true, 6), (42, true, 12), (43, true, 12), (44, true, 12), (45, true, 30), (46, true, 30), (47, true, 15), (48, true, 45), (49, true, 8), (50, true, 30), (51, true, 30), (52, true, 15), (53, true, 12), (54, true, 18), (55, true, 33), (56, true, 43), (57, true, 43), (58, true, 30), (59, true, 15), (60, true, 8), (61, true, 8), (62, true, 15), (63, true, 8), (64, true, 8), (65, true, 15), (66, true, 15), (67, true, 2), (68, true, 8), (69, true, 5), (70, true, 81)])
    (bcert := [(1636, false, 15), (1637, false, 15), (1638, false, 15), (1640, false, 15), (1641, false, 15), (1644, false, 15), (1645, false, 7), (1646, false, 15), (1652, false, 15), (1653, false, 15), (1654, false, 2), (1656, false, 15), (1657, false, 15), (1700, false, 15), (1701, false, 13), (1702, false, 2), (1704, false, 13), (1705, false, 13), (1708, false, 7), (1709, false, 5), (1710, false, 2), (1716, false, 13), (1717, false, 13), (1720, false, 13), (1721, false, 13), (1764, false, 15), (1765, false, 15), (1766, false, 15), (1768, false, 15), (1769, false, 15), (1772, false, 15), (1773, false, 7), (1774, false, 15), (1780, false, 15), (1781, false, 15), (1782, false, 2), (1784, false, 15), (1785, false, 15), (1892, false, 15), (1894, false, 15), (1900, false, 15), (1902, false, 15), (1956, false, 2), (1958, false, 2), (1964, false, 2), (1966, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R479J85t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
