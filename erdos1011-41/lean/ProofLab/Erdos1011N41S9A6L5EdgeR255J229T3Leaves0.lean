import ProofLab.Erdos1011N41S9A6L5EdgeR255J229T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R255J229t3_sparse0)
    (cert := [(0, true, 129), (1, true, 132), (2, true, 124), (3, true, 124), (4, true, 124), (5, true, 137), (6, true, 136), (7, true, 129), (8, true, 137), (9, true, 129), (10, true, 129), (11, true, 5), (12, true, 8), (13, true, 5), (14, true, 8), (15, true, 5), (16, true, 8), (17, true, 5), (18, true, 8), (19, true, 5), (20, true, 8), (21, true, 5), (22, true, 8), (23, true, 1), (24, true, 5), (25, true, 8), (26, true, 132), (27, true, 128), (28, true, 132), (29, true, 128), (30, true, 129), (31, true, 1), (32, true, 4), (33, true, 1), (34, true, 4), (35, true, 1), (36, true, 1), (37, true, 4), (38, true, 1), (39, true, 4), (40, true, 1), (41, true, 1), (42, true, 4), (43, true, 1), (44, true, 1), (45, true, 4), (46, true, 1), (47, true, 1), (48, true, 125), (49, true, 124), (50, true, 35), (51, true, 89), (52, true, 105), (53, true, 22), (54, true, 124), (55, true, 61), (56, true, 1), (57, true, 137), (58, true, 137), (59, true, 137), (60, true, 129), (61, true, 129), (62, true, 129), (63, true, 124), (64, true, 4), (65, true, 1), (66, true, 4), (67, true, 1), (68, true, 4), (69, true, 1), (70, true, 4), (71, true, 1), (72, true, 4), (73, true, 1), (74, true, 4), (75, true, 1), (76, true, 4), (77, true, 1), (78, true, 4), (79, true, 1), (80, true, 4), (81, true, 4), (82, true, 4)])
    (bcert := [(102, false, 123), (108, false, 123), (110, false, 246), (116, false, 123), (118, false, 246), (358, false, 115), (364, false, 119), (366, false, 238), (372, false, 119), (374, false, 241), (1380, false, 4), (1381, false, 4), (1382, false, 4), (1384, false, 4), (1388, false, 4), (1390, false, 3), (1396, false, 4), (1400, false, 4), (1412, false, 4), (1413, false, 4), (1414, false, 4), (1444, false, 4), (1445, false, 4), (1446, false, 4), (1476, false, 4), (1477, false, 4), (1478, false, 4), (1508, false, 4), (1509, false, 4), (1510, false, 4), (1540, false, 4), (1541, false, 4), (1542, false, 4), (1572, false, 4), (1573, false, 4), (1574, false, 4), (1604, false, 4), (1605, false, 4), (1606, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R255J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
