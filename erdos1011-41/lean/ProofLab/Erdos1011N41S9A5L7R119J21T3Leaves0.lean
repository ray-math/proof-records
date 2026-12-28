import ProofLab.Erdos1011N41S9A5L7R119J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t3_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (4, true, 8), (6, true, 8), (9, true, 8), (11, true, 12), (12, true, 28), (15, true, 8), (16, true, 16), (17, true, 2), (18, true, 8), (20, true, 4), (21, true, 150), (23, true, 26), (24, true, 26), (25, true, 8), (26, true, 18), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 8), (31, true, 4), (32, true, 26), (33, true, 8), (34, true, 10), (35, true, 8), (37, true, 62), (42, true, 8), (43, true, 4), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 8), (48, true, 20), (49, true, 8), (50, true, 13), (51, true, 5), (52, true, 8), (53, true, 8), (58, false, 8), (59, false, 4), (62, false, 150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t3_sparse0)
    (cert := [(0, true, 7), (1, true, 3), (2, true, 5), (3, true, 9), (5, true, 1), (6, true, 3), (7, true, 5), (8, true, 9), (9, true, 4), (10, true, 9), (11, true, 16), (12, true, 29), (13, true, 2), (14, true, 2), (19, true, 5), (20, true, 9), (22, true, 5), (28, true, 9), (29, true, 9), (30, true, 14), (31, true, 2), (36, true, 5), (38, true, 5), (39, true, 5), (40, true, 14), (41, true, 5), (43, true, 7), (44, true, 9), (45, true, 9), (46, true, 9), (47, true, 10), (48, true, 19), (49, true, 5), (51, true, 17), (52, true, 2), (53, true, 5), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (59, false, 9), (60, false, 5), (62, true, 5)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1268, false, 2), (1270, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1286, false, 2), (1288, false, 2), (1316, false, 2), (1318, false, 2), (1380, false, 2), (1381, false, 2), (1382, false, 2), (1384, false, 2), (1396, false, 2), (1398, false, 2), (1400, false, 2), (1412, false, 2), (1413, false, 2), (1414, false, 2), (1416, false, 2), (1444, false, 2), (1446, false, 2), (1508, false, 2), (1509, false, 2), (1510, false, 2), (1512, false, 2), (1524, false, 2), (1526, false, 2), (1528, false, 2), (1540, false, 2), (1541, false, 2), (1542, false, 2), (1544, false, 2), (1572, false, 2), (1574, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
