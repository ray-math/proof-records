import ProofLab.Erdos1011N41S10A5L9R477J85T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 2 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 2 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t2_sparse2)
    (cert := [(0, true, 520), (1, true, 78), (2, true, 106), (3, true, 496), (4, true, 130), (5, true, 78), (6, true, 130), (7, true, 520), (8, true, 130), (9, true, 684), (10, true, 130), (11, true, 496), (12, true, 520), (13, true, 154), (14, true, 130), (15, true, 24), (16, true, 52), (17, true, 24), (18, true, 130), (19, true, 36), (20, true, 188), (23, true, 130), (24, true, 130), (25, true, 212), (26, true, 130), (27, true, 130), (28, true, 130), (29, true, 52), (30, true, 52), (31, true, 48), (32, true, 82), (33, true, 34), (34, true, 154), (35, true, 72), (36, true, 52), (37, true, 26), (38, true, 26), (39, true, 52), (40, true, 52), (41, true, 78), (42, true, 104), (43, true, 130), (44, true, 130), (45, true, 106), (46, true, 130), (47, true, 24), (48, true, 130), (49, true, 496), (50, true, 130), (51, true, 130), (52, true, 36), (53, true, 224), (54, true, 130), (55, true, 26), (56, true, 39), (57, true, 468), (58, true, 496), (59, true, 496), (60, true, 130), (61, true, 780), (62, true, 390), (63, true, 390), (64, true, 342), (65, true, 24), (66, true, 24), (67, false, 166), (68, false, 188), (70, true, 130), (71, true, 130), (72, true, 496), (73, true, 130)])
    (bcert := [(1126, false, 390), (1134, false, 390), (1142, false, 390), (1156, false, 390), (1157, false, 390), (1160, false, 390), (1161, false, 390), (1164, false, 390), (1165, false, 366), (1190, false, 390), (1198, false, 366), (1206, false, 366), (1254, false, 390), (1262, false, 390), (1270, false, 390), (1284, false, 390), (1285, false, 390), (1288, false, 390), (1289, false, 390), (1292, false, 390), (1293, false, 366), (1382, false, 390), (1390, false, 390), (1412, false, 390), (1420, false, 390), (1446, false, 24), (1454, false, 24), (1636, false, 780), (1637, false, 780), (1638, false, 390), (1640, false, 780), (1641, false, 780), (1644, false, 780), (1645, false, 438), (1646, false, 390), (1652, false, 780), (1653, false, 780), (1654, false, 24), (1656, false, 780), (1657, false, 780), (1668, false, 390), (1669, false, 24), (1672, false, 24), (1673, false, 24), (1676, false, 390), (1677, false, 24), (1700, false, 780), (1701, false, 756), (1702, false, 24), (1704, false, 756), (1705, false, 756), (1708, false, 438), (1709, false, 414), (1710, false, 24), (1716, false, 756), (1717, false, 756), (1720, false, 756), (1721, false, 756), (1764, false, 780), (1765, false, 414), (1766, false, 390), (1768, false, 414), (1769, false, 414), (1772, false, 780), (1773, false, 414), (1774, false, 390), (1780, false, 414), (1781, false, 414), (1782, false, 24), (1784, false, 414), (1785, false, 414), (1796, false, 390), (1797, false, 24), (1800, false, 24), (1801, false, 24), (1804, false, 390), (1805, false, 24), (1892, false, 780), (1894, false, 390), (1896, false, 756), (1900, false, 780), (1902, false, 390), (1908, false, 756), (1912, false, 756), (1924, false, 390), (1932, false, 390), (1956, false, 780), (1958, false, 24), (1960, false, 756), (1964, false, 438), (1966, false, 24), (1972, false, 756), (1976, false, 756)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 2 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 2 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t2_sparse2)
    (cert := [(9, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (68, false, 1), (69, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
