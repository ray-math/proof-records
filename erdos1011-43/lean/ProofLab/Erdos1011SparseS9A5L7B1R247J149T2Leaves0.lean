import ProofLab.Erdos1011SparseS9A5L7B1R247J149T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l7_R247J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 57 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 57 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l7_R247J149t2_sparse0)
    (cert := [(3, true, 4), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 4), (12, true, 2), (13, true, 2), (14, true, 14), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 2), (27, true, 96), (30, true, 4), (31, true, 4), (33, true, 18), (36, true, 4), (38, true, 4), (42, true, 4), (43, true, 4), (44, true, 4), (46, true, 18), (48, true, 4), (49, true, 10), (50, true, 4), (51, true, 18), (53, true, 4), (54, true, 4), (55, true, 2), (56, true, 4), (57, true, 4), (58, true, 36), (67, true, 9), (78, false, 96)])
    (bcert := [(366, false, 10), (396, false, 10), (428, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l7_R247J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 57 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 57 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l7_R247J149t2_sparse0)
    (cert := [(0, true, 16), (1, true, 10), (2, true, 6), (4, true, 11), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 16), (13, true, 10), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 6), (20, true, 4), (24, true, 6), (25, true, 4), (26, true, 2), (28, true, 10), (29, true, 5), (31, true, 11), (32, true, 4), (34, true, 4), (35, true, 5), (36, true, 1), (37, true, 7), (38, true, 7), (39, true, 6), (40, true, 4), (41, true, 5), (42, true, 5), (43, true, 5), (44, true, 5), (45, true, 10), (47, true, 4), (48, true, 4), (52, true, 4), (56, true, 4), (59, true, 6), (60, true, 2), (61, true, 6), (62, true, 6), (63, true, 2), (64, true, 4), (65, true, 4), (66, true, 1), (68, true, 16), (69, true, 16), (70, true, 10), (71, true, 10), (72, true, 12), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (77, true, 6), (78, true, 10)])
    (bcert := [(1132, false, 6), (1133, false, 6), (1134, false, 6), (1164, false, 6), (1165, false, 6), (1166, false, 6), (1196, false, 6), (1198, false, 6), (1260, false, 6), (1261, false, 6), (1262, false, 6), (1292, false, 6), (1293, false, 6), (1294, false, 6), (1380, false, 6), (1381, false, 6), (1382, false, 6), (1384, false, 6), (1385, false, 6), (1396, false, 6), (1398, false, 6), (1412, false, 6), (1413, false, 6), (1414, false, 6), (1416, false, 6), (1417, false, 6), (1444, false, 6), (1446, false, 6), (1460, false, 6), (1462, false, 6), (1508, false, 6), (1509, false, 6), (1510, false, 6), (1512, false, 6), (1513, false, 6), (1540, false, 6), (1541, false, 6), (1542, false, 6), (1544, false, 6), (1545, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

