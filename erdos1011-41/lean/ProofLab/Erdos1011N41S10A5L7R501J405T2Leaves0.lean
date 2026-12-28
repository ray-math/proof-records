import ProofLab.Erdos1011N41S10A5L7R501J405T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J405t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 405 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 405 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J405t2_sparse0)
    (cert := [(0, true, 28), (1, true, 1), (2, true, 25), (3, true, 22), (4, true, 14), (5, true, 25), (6, true, 22), (7, true, 22), (8, true, 3), (9, true, 21), (10, true, 1), (11, true, 22), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 1), (22, true, 2), (23, true, 22), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 22), (30, true, 10), (31, true, 9), (32, true, 3), (33, true, 3), (34, true, 28), (35, true, 4), (36, true, 12), (37, true, 22), (38, true, 3), (39, true, 19), (40, true, 25), (41, true, 16), (42, true, 3), (43, true, 22), (44, true, 3), (45, true, 3), (46, true, 3), (47, true, 3), (48, true, 3), (49, true, 22), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 3), (55, true, 22), (56, true, 22), (57, true, 10), (58, true, 12), (59, true, 22), (60, true, 22), (61, true, 22), (62, true, 3), (63, true, 1), (64, true, 2), (65, true, 11), (66, true, 25), (67, true, 6), (68, true, 28), (69, true, 28), (70, true, 28), (71, true, 25), (72, true, 25), (73, true, 28), (74, true, 21), (75, true, 3), (76, true, 3), (77, true, 3), (78, true, 3), (79, true, 3), (80, true, 3), (81, true, 3), (82, true, 3), (83, true, 3), (84, true, 3), (85, true, 3), (86, true, 3), (87, true, 3), (88, true, 3), (89, true, 3), (90, true, 3), (91, true, 3), (92, true, 3), (93, true, 3), (94, true, 3), (95, true, 3), (96, true, 3), (97, true, 3), (98, true, 3), (99, true, 3), (100, true, 3), (101, true, 3), (102, true, 3), (103, true, 3), (104, true, 3), (105, true, 3), (106, true, 3), (107, true, 3)])
    (bcert := [(1126, false, 3), (1142, false, 3), (1158, false, 3), (1190, false, 3), (1206, false, 3), (1254, false, 3), (1382, false, 3), (1510, false, 3), (1636, false, 3), (1637, false, 3), (1638, false, 3), (1640, false, 3), (1641, false, 3), (1652, false, 3), (1654, false, 3), (1668, false, 3), (1670, false, 3), (1700, false, 3), (1702, false, 3), (1716, false, 3), (1718, false, 3), (1764, false, 3), (1765, false, 3), (1766, false, 3), (1768, false, 3), (1769, false, 3), (1892, false, 3), (1893, false, 3), (1894, false, 3), (1896, false, 3), (1897, false, 3), (2020, false, 3), (2021, false, 3), (2022, false, 3), (2024, false, 3), (2025, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J405t2_sparse0_subset r hr


end ProofLab.Erdos1011N41
