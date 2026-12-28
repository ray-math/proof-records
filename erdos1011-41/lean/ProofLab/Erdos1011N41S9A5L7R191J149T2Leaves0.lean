import ProofLab.Erdos1011N41S9A5L7R191J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R191J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 191 149 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 191 149 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R191J149t2_sparse0)
    (cert := [(0, true, 220), (2, true, 40), (3, true, 10), (5, true, 90), (6, true, 220), (7, true, 120), (8, true, 130), (9, true, 120), (11, true, 130), (12, true, 100), (13, true, 90), (15, true, 110), (16, true, 110), (17, true, 10), (18, true, 10), (19, true, 28), (20, true, 80), (21, true, 80), (22, true, 20), (23, true, 70), (24, true, 40), (25, true, 40), (26, true, 19), (27, true, 10), (28, true, 19), (29, true, 9), (30, true, 222), (32, true, 110), (33, true, 110), (34, true, 28), (35, true, 110), (36, true, 100), (37, true, 100), (38, true, 130), (39, true, 100), (40, true, 100), (41, true, 90), (42, true, 220), (45, true, 28), (46, true, 28), (47, true, 28), (48, true, 28), (49, true, 248), (53, true, 28), (56, true, 28), (57, true, 10), (58, true, 92), (59, true, 36), (60, true, 120), (61, true, 28), (62, true, 82), (63, true, 220), (64, true, 182), (65, true, 229), (66, true, 210), (67, true, 120), (68, true, 100), (69, true, 10), (74, true, 10), (75, true, 90), (77, true, 10), (78, true, 80), (79, true, 10), (80, false, 19), (81, false, 222)])
    (bcert := [(428, false, 40), (1188, false, 10), (1190, false, 10), (1192, false, 10), (1196, false, 10), (1198, false, 10), (1204, false, 10), (1208, false, 10), (1316, false, 10), (1380, false, 100), (1381, false, 100), (1382, false, 100), (1384, false, 100), (1385, false, 100), (1388, false, 100), (1389, false, 90), (1390, false, 100), (1396, false, 100), (1397, false, 100), (1398, false, 90), (1400, false, 100), (1401, false, 100), (1412, false, 100), (1414, false, 100), (1420, false, 100), (1422, false, 100), (1444, false, 10), (1446, false, 10), (1448, false, 10), (1452, false, 10), (1454, false, 10), (1460, false, 10), (1464, false, 10), (1508, false, 100), (1509, false, 90), (1510, false, 90), (1512, false, 90), (1513, false, 90), (1516, false, 90), (1517, false, 80), (1518, false, 90), (1524, false, 90), (1525, false, 90), (1526, false, 80), (1528, false, 90), (1529, false, 90), (1540, false, 10), (1542, false, 10), (1548, false, 10), (1550, false, 10), (1572, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R191J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R191J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 191 149 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 191 149 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R191J149t2_sparse0)
    (cert := [(0, true, 20), (1, true, 7), (2, true, 3), (4, true, 13), (5, true, 10), (6, true, 20), (7, true, 12), (8, true, 13), (9, true, 12), (10, true, 4), (11, true, 12), (12, true, 4), (13, true, 5), (14, true, 2), (15, true, 8), (16, true, 8), (20, true, 7), (21, true, 7), (23, true, 7), (24, true, 3), (25, true, 4), (31, true, 12), (32, true, 8), (33, true, 8), (35, true, 8), (36, true, 11), (37, true, 11), (38, true, 2), (39, true, 11), (40, true, 11), (41, true, 2), (43, true, 16), (44, true, 1), (50, true, 8), (51, true, 8), (52, true, 1), (54, true, 1), (55, true, 1), (57, true, 1), (58, true, 4), (60, true, 12), (62, true, 8), (63, true, 20), (64, true, 20), (65, true, 20), (66, true, 20), (67, true, 12), (68, true, 9), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 8), (76, true, 1), (77, true, 1), (78, true, 7), (81, true, 12)])
    (bcert := [(1188, false, 1), (1190, false, 1), (1192, false, 1), (1196, false, 1), (1198, false, 1), (1204, false, 1), (1208, false, 1), (1316, false, 1), (1320, false, 1), (1332, false, 1), (1336, false, 1), (1380, false, 8), (1381, false, 8), (1382, false, 8), (1384, false, 8), (1385, false, 8), (1388, false, 8), (1389, false, 7), (1390, false, 8), (1396, false, 8), (1397, false, 8), (1398, false, 7), (1400, false, 8), (1401, false, 8), (1412, false, 8), (1414, false, 8), (1420, false, 8), (1422, false, 8), (1508, false, 8), (1509, false, 8), (1510, false, 7), (1512, false, 8), (1513, false, 8), (1516, false, 7), (1517, false, 7), (1518, false, 7), (1524, false, 8), (1525, false, 8), (1526, false, 7), (1528, false, 8), (1529, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R191J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
