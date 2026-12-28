import ProofLab.Erdos1011N41S9A5L7R191J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R191J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 191 149 2 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 191 149 2 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R191J149t2_sparse1)
    (cert := [(0, true, 90), (1, true, 10), (2, true, 33), (3, true, 27), (4, true, 96), (5, true, 60), (6, true, 51), (7, true, 8), (8, true, 41), (9, true, 6), (10, true, 36), (11, true, 43), (12, true, 43), (13, true, 6), (14, true, 6), (15, true, 27), (16, true, 9), (17, true, 6), (18, true, 36), (19, true, 39), (20, true, 3), (21, true, 36), (22, true, 51), (23, true, 51), (24, true, 43), (25, true, 43), (26, true, 43), (27, true, 38), (28, true, 44), (29, true, 47), (30, true, 38), (31, true, 44), (32, true, 43), (33, true, 86), (34, true, 9), (35, true, 45), (36, true, 41), (37, true, 9), (38, true, 9), (39, true, 9), (40, true, 9), (41, true, 45), (42, true, 37), (43, true, 4), (44, true, 43), (45, true, 90), (46, true, 90), (47, true, 96), (48, true, 96), (49, true, 45), (50, true, 60), (51, true, 9), (52, true, 9), (53, true, 9), (54, true, 9), (55, true, 9), (56, true, 51), (57, true, 9), (58, true, 9), (59, true, 36), (60, true, 6), (61, true, 102)])
    (bcert := [(428, false, 4), (1188, false, 9), (1190, false, 9), (1192, false, 9), (1196, false, 9), (1198, false, 9), (1204, false, 9), (1208, false, 9), (1316, false, 9), (1320, false, 9), (1332, false, 9), (1336, false, 9), (1380, false, 51), (1381, false, 51), (1382, false, 51), (1384, false, 51), (1385, false, 45), (1388, false, 51), (1389, false, 42), (1390, false, 51), (1396, false, 51), (1397, false, 45), (1398, false, 42), (1400, false, 51), (1401, false, 45), (1412, false, 51), (1413, false, 6), (1414, false, 51), (1416, false, 6), (1420, false, 51), (1421, false, 6), (1422, false, 51), (1508, false, 51), (1509, false, 45), (1510, false, 42), (1512, false, 51), (1513, false, 45), (1516, false, 42), (1517, false, 36), (1518, false, 42), (1524, false, 51), (1525, false, 45), (1526, false, 42), (1528, false, 51), (1529, false, 45), (1540, false, 6), (1542, false, 6), (1544, false, 6), (1548, false, 6), (1550, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R191J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
