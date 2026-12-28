import ProofLab.Erdos1011N41S9A5L7R247J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse0)
    (cert := [(0, true, 127), (1, true, 15), (2, true, 14), (3, true, 61), (4, true, 132), (5, true, 86), (6, true, 123), (7, true, 82), (8, true, 172), (9, true, 36), (10, true, 21), (11, true, 36), (12, true, 36), (13, true, 25), (15, true, 12), (16, true, 111), (17, true, 123), (18, true, 24), (19, true, 25), (20, true, 4), (21, true, 25), (22, true, 37), (24, true, 4), (26, true, 37), (27, true, 1506), (29, true, 36), (31, true, 108), (32, true, 108), (34, true, 258), (36, true, 36), (37, true, 108), (39, true, 108), (40, true, 4), (41, true, 72), (42, true, 36), (43, true, 54), (44, true, 148), (45, true, 54), (46, true, 72), (47, true, 258), (49, true, 21), (50, true, 262), (52, true, 4), (53, true, 258), (57, true, 86), (58, true, 86), (59, true, 86), (60, true, 516), (63, true, 36), (65, true, 4), (66, true, 65), (68, true, 4), (70, true, 33), (72, true, 37), (75, true, 7), (77, true, 29), (78, true, 36), (79, true, 93), (81, true, 144), (82, true, 112), (83, true, 86), (84, true, 70), (85, true, 4), (86, true, 4), (87, true, 25), (88, true, 4), (90, true, 4), (91, true, 29), (92, true, 4), (94, true, 33), (95, true, 37), (97, true, 37), (98, true, 33), (99, true, 21), (100, true, 12), (101, true, 4), (102, true, 4), (103, true, 21), (104, false, 1506)])
    (bcert := [(366, false, 78), (396, false, 78), (428, false, 38), (1132, false, 33), (1133, false, 33), (1134, false, 33), (1164, false, 33), (1165, false, 29), (1166, false, 33), (1196, false, 33), (1198, false, 33), (1260, false, 33), (1261, false, 8), (1262, false, 29), (1292, false, 29), (1293, false, 4), (1294, false, 29), (1380, false, 37), (1381, false, 37), (1382, false, 37), (1384, false, 37), (1385, false, 16), (1396, false, 37), (1398, false, 33), (1400, false, 21), (1412, false, 37), (1413, false, 33), (1414, false, 37), (1416, false, 33), (1417, false, 12), (1444, false, 37), (1446, false, 37), (1460, false, 16), (1462, false, 12), (1508, false, 37), (1509, false, 12), (1510, false, 33), (1512, false, 33), (1513, false, 12), (1524, false, 25), (1526, false, 21), (1528, false, 21), (1540, false, 33), (1541, false, 8), (1542, false, 33), (1544, false, 29), (1545, false, 8), (1572, false, 4), (1588, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse0)
    (cert := [(0, true, 30), (1, true, 8), (4, true, 26), (5, true, 22), (6, true, 26), (7, true, 22), (8, true, 22), (9, true, 11), (11, true, 11), (12, true, 11), (13, true, 4), (14, true, 4), (17, true, 30), (18, true, 14), (22, true, 8), (23, true, 4), (25, true, 8), (28, true, 22), (29, true, 11), (30, true, 217), (31, true, 15), (32, true, 15), (33, true, 25), (35, true, 44), (36, true, 11), (37, true, 15), (38, true, 5), (39, true, 15), (41, true, 22), (42, true, 11), (43, true, 15), (45, true, 15), (46, true, 22), (48, true, 44), (49, true, 22), (51, true, 22), (54, true, 22), (55, true, 22), (56, true, 4), (57, true, 44), (61, true, 88), (62, true, 3), (64, true, 8), (67, true, 11), (69, true, 4), (71, true, 4), (73, true, 2), (74, true, 2), (76, true, 11), (78, true, 11), (79, true, 11), (80, true, 26), (81, true, 30), (82, true, 12), (83, true, 22), (84, true, 4), (85, true, 4), (89, true, 4), (93, true, 4), (95, true, 4), (96, true, 4), (100, true, 4), (102, true, 4), (104, true, 22), (105, false, 217)])
    (bcert := [(396, false, 20), (428, false, 25), (1132, false, 4), (1133, false, 4), (1134, false, 4), (1164, false, 4), (1166, false, 4), (1196, false, 4), (1198, false, 4), (1260, false, 4), (1261, false, 4), (1380, false, 4), (1381, false, 4), (1382, false, 4), (1384, false, 4), (1385, false, 4), (1388, false, 4), (1389, false, 4), (1390, false, 4), (1396, false, 4), (1412, false, 4), (1414, false, 4), (1420, false, 4), (1422, false, 4), (1444, false, 4), (1446, false, 4), (1452, false, 4), (1454, false, 4), (1460, false, 4), (1508, false, 4), (1509, false, 4), (1512, false, 4), (1513, false, 4), (1516, false, 4), (1517, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
