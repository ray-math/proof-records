import ProofLab.Erdos1011N41S10A5L9R503J85T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R503J85t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 503 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 503 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R503J85t2_sparse2)
    (cert := [(0, true, 172), (1, true, 52), (2, true, 92), (3, true, 172), (4, true, 120), (5, true, 18), (6, true, 120), (7, true, 62), (8, true, 172), (9, true, 102), (10, true, 172), (11, true, 68), (12, true, 2), (13, true, 142), (14, true, 68), (15, true, 52), (16, true, 172), (17, true, 150), (18, true, 30), (19, true, 8), (20, true, 16), (21, true, 14), (22, true, 52), (23, true, 52), (24, true, 22), (25, true, 52), (26, true, 120), (27, true, 120), (28, true, 52), (29, true, 120), (30, true, 30), (31, true, 120), (32, true, 30), (33, true, 120), (34, true, 36), (35, true, 16), (36, true, 22), (37, true, 52), (38, true, 22), (39, true, 150), (40, true, 30), (41, true, 120), (42, true, 24), (43, true, 28), (44, true, 52), (45, true, 172), (46, true, 120), (47, true, 30), (48, true, 22), (49, true, 22), (50, true, 75), (51, true, 172), (52, true, 142), (53, true, 142), (54, true, 120), (55, true, 74), (56, true, 8), (57, true, 52), (58, true, 52), (59, true, 22), (60, true, 52), (61, true, 22), (62, true, 52), (63, true, 52), (64, true, 22), (65, true, 22), (66, true, 52), (67, true, 22), (68, true, 22), (69, true, 30), (70, true, 120), (71, true, 172), (72, true, 120), (73, true, 120)])
    (bcert := [(1132, false, 22), (1133, false, 22), (1134, false, 22), (1164, false, 22), (1165, false, 22), (1166, false, 22), (1196, false, 22), (1198, false, 22), (1260, false, 22), (1261, false, 22), (1262, false, 22), (1292, false, 22), (1293, false, 22), (1294, false, 22), (1388, false, 22), (1390, false, 22), (1420, false, 22), (1422, false, 22), (1636, false, 52), (1637, false, 52), (1638, false, 52), (1640, false, 52), (1641, false, 52), (1652, false, 52), (1653, false, 52), (1656, false, 52), (1657, false, 52), (1668, false, 52), (1670, false, 52), (1700, false, 52), (1701, false, 52), (1702, false, 30), (1704, false, 52), (1705, false, 52), (1716, false, 52), (1717, false, 52), (1720, false, 52), (1721, false, 52), (1764, false, 52), (1766, false, 52), (1796, false, 52), (1798, false, 52), (1892, false, 52), (1894, false, 52), (1896, false, 52), (1908, false, 52), (1912, false, 52), (1924, false, 52), (1926, false, 52), (1956, false, 52), (1958, false, 30), (1960, false, 52), (1972, false, 52), (1976, false, 52)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R503J85t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
