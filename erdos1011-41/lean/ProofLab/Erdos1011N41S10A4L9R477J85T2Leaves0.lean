import ProofLab.Erdos1011N41S10A4L9R477J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l9_R477J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 477 85 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 477 85 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l9_R477J85t2_sparse0)
    (cert := [(0, true, 44), (1, true, 44), (3, true, 304), (5, true, 44), (6, true, 304), (7, true, 44), (12, true, 22), (13, true, 44), (14, true, 44), (15, true, 304), (17, true, 44), (18, true, 86), (20, true, 44), (21, true, 218), (22, true, 44), (23, true, 174), (24, true, 86), (25, true, 66), (26, true, 110), (28, true, 22), (29, true, 44), (30, true, 44), (31, true, 2), (32, true, 108), (35, true, 110), (38, true, 700), (40, true, 110), (41, true, 110), (45, true, 110), (47, true, 110), (49, true, 194), (50, true, 26), (51, true, 110), (54, true, 110), (57, true, 44), (58, true, 44), (59, true, 22), (60, true, 44), (61, true, 44), (62, true, 22), (63, true, 110), (66, true, 110), (68, true, 2), (69, true, 218), (70, true, 110), (72, true, 110), (73, true, 104), (74, true, 20), (75, true, 20), (76, true, 56), (77, true, 20), (78, true, 55), (80, true, 44), (81, true, 44), (83, true, 44), (92, false, 700)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l9_R477J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l9_R477J85t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 477 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 477 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l9_R477J85t2_sparse0)
    (cert := [(0, true, 12), (1, true, 2), (2, true, 8), (4, true, 8), (6, true, 28), (7, true, 8), (8, true, 8), (9, true, 2), (10, true, 6), (11, true, 2), (12, true, 26), (14, true, 8), (15, true, 36), (16, true, 8), (18, true, 36), (19, true, 26), (21, true, 36), (22, true, 8), (23, true, 10), (25, true, 2), (26, true, 10), (27, true, 6), (32, true, 10), (33, true, 70), (34, true, 10), (36, true, 18), (37, true, 8), (39, true, 8), (40, true, 10), (42, true, 2), (43, true, 4), (44, true, 6), (46, true, 2), (47, true, 8), (48, true, 14), (49, true, 6), (52, true, 6), (53, true, 8), (55, true, 4), (56, true, 2), (57, true, 6), (60, true, 6), (64, true, 10), (65, true, 8), (66, true, 10), (67, true, 2), (69, true, 18), (71, true, 10), (72, true, 10), (74, true, 6), (75, true, 8), (77, true, 6), (78, true, 1), (79, true, 4), (80, true, 26), (81, true, 26), (82, true, 26), (83, true, 8), (84, true, 28), (85, true, 8), (86, true, 8), (87, true, 8), (88, true, 18), (89, true, 10), (90, true, 10), (91, true, 8), (92, true, 8), (93, false, 70)])
    (bcert := [(1126, false, 10), (1134, false, 10), (1142, false, 10), (1156, false, 18), (1157, false, 18), (1160, false, 18), (1161, false, 18), (1164, false, 18), (1165, false, 18), (1190, false, 10), (1198, false, 2), (1206, false, 10), (1254, false, 10), (1262, false, 10), (1270, false, 2), (1284, false, 18), (1285, false, 18), (1288, false, 18), (1289, false, 18), (1292, false, 18), (1293, false, 18), (1382, false, 10), (1390, false, 10), (1412, false, 18), (1420, false, 18), (1636, false, 28), (1637, false, 28), (1638, false, 10), (1640, false, 28), (1641, false, 28), (1644, false, 28), (1645, false, 10), (1646, false, 10), (1652, false, 28), (1653, false, 28), (1656, false, 28), (1657, false, 28), (1668, false, 18), (1676, false, 18), (1700, false, 28), (1701, false, 28), (1704, false, 28), (1705, false, 28), (1708, false, 10), (1709, false, 10), (1716, false, 28), (1717, false, 28), (1720, false, 28), (1764, false, 28), (1765, false, 10), (1766, false, 10), (1768, false, 10), (1769, false, 10), (1772, false, 28), (1773, false, 10), (1774, false, 10), (1780, false, 10), (1781, false, 10), (1784, false, 10), (1796, false, 18), (1804, false, 18), (1892, false, 28), (1894, false, 10), (1896, false, 28), (1900, false, 28), (1902, false, 10), (1908, false, 28), (1912, false, 28), (1924, false, 18), (1932, false, 18), (1956, false, 28), (1960, false, 28), (1964, false, 10), (1972, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l9_R477J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
