import ProofLab.Erdos1011N41S9A5L7R119J21T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(392, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(392, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse2)
    (cert := [(0, true, 65), (1, true, 38), (2, true, 15), (3, true, 40), (4, true, 32), (5, true, 60), (6, true, 55), (8, true, 70), (9, true, 5), (11, true, 70), (13, true, 65), (15, true, 10), (16, true, 5), (17, true, 5), (18, true, 35), (19, true, 22), (22, true, 35), (23, true, 38), (25, true, 35), (27, true, 60), (28, true, 22), (30, true, 60), (31, true, 60), (32, true, 70), (33, true, 35), (37, true, 35), (39, true, 35), (41, true, 22), (42, true, 22), (44, true, 70), (45, true, 35), (48, true, 22), (50, true, 22), (52, true, 60), (53, true, 16), (54, true, 16), (56, true, 35), (58, true, 35), (60, true, 70), (61, true, 35), (62, true, 55), (63, true, 25), (64, true, 25), (66, true, 22), (67, true, 13), (69, true, 65), (70, true, 20), (71, true, 5), (72, true, 5), (73, true, 5), (74, true, 5), (78, false, 35), (82, true, 38), (85, true, 60), (86, true, 190)])
    (bcert := [(1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1268, false, 5), (1270, false, 5), (1272, false, 5), (1284, false, 5), (1285, false, 5), (1286, false, 5), (1288, false, 5), (1316, false, 5), (1318, false, 5), (1380, false, 5), (1381, false, 5), (1382, false, 5), (1384, false, 5), (1396, false, 5), (1398, false, 5), (1400, false, 5), (1412, false, 5), (1413, false, 5), (1414, false, 5), (1416, false, 5), (1444, false, 5), (1446, false, 5), (1508, false, 5), (1509, false, 5), (1510, false, 5), (1512, false, 5), (1524, false, 5), (1526, false, 5), (1528, false, 5), (1540, false, 5), (1541, false, 5), (1542, false, 5), (1544, false, 5), (1572, false, 5), (1574, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse2)
    (cert := [(0, true, 9), (2, true, 7), (3, true, 2), (4, true, 9), (5, true, 9), (6, true, 2), (7, true, 7), (10, true, 9), (11, true, 9), (12, true, 7), (13, true, 9), (14, true, 9), (15, true, 3), (18, true, 2), (19, true, 3), (20, true, 9), (21, true, 2), (23, true, 9), (24, true, 2), (26, true, 74), (29, true, 12), (33, true, 2), (34, true, 9), (35, true, 9), (36, true, 2), (38, true, 2), (40, true, 6), (41, true, 6), (42, true, 9), (43, true, 3), (44, true, 7), (46, true, 5), (47, true, 2), (49, true, 12), (51, true, 12), (55, true, 24), (57, true, 2), (59, true, 9), (60, true, 5), (61, true, 2), (62, true, 7), (63, true, 7), (65, true, 2), (68, true, 4), (69, true, 9), (70, true, 7), (78, false, 2), (82, true, 9), (84, true, 18), (85, false, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
