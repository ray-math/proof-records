import ProofLab.Erdos1011N41S9A5L7R119J21T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse1)
    (cert := [(0, true, 3), (3, true, 3), (4, true, 2), (6, true, 3), (7, true, 3), (8, true, 1), (9, true, 2), (10, true, 1), (11, true, 1), (12, true, 3), (13, true, 1), (14, true, 2), (15, true, 1), (16, true, 3), (17, true, 2), (19, true, 3), (20, true, 4), (21, true, 1), (22, true, 1), (23, true, 17), (25, true, 4), (27, true, 2), (29, true, 1), (30, true, 2), (31, true, 2), (33, true, 2), (34, true, 2), (35, true, 3), (36, true, 1), (37, true, 1), (38, true, 3), (39, true, 1), (40, true, 1), (41, true, 4), (42, true, 4), (46, true, 8), (48, true, 2), (50, true, 3), (51, true, 3), (53, true, 2), (55, true, 3), (56, true, 1), (57, true, 2), (58, true, 2), (60, true, 3), (68, false, 2), (72, true, 3), (73, true, 4), (74, false, 1), (75, false, 17)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(392, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(392, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse1)
    (cert := [(0, true, 33), (1, true, 16), (2, true, 16), (4, true, 17), (5, true, 1), (6, true, 16), (7, true, 16), (8, true, 16), (10, true, 72), (11, true, 33), (12, true, 33), (13, true, 32), (14, true, 24), (18, true, 24), (19, true, 16), (20, true, 145), (22, true, 24), (24, true, 16), (26, true, 57), (28, true, 24), (29, true, 72), (30, true, 24), (32, true, 24), (37, true, 33), (38, true, 9), (39, true, 9), (40, true, 21), (43, true, 16), (44, true, 16), (45, true, 16), (47, true, 24), (49, true, 9), (50, true, 9), (51, true, 42), (52, true, 12), (53, true, 16), (54, true, 8), (55, true, 16), (57, true, 56), (59, true, 24), (60, true, 16), (61, true, 16), (62, true, 17), (63, true, 17), (64, true, 17), (68, false, 24), (72, true, 16), (73, true, 145), (74, false, 72), (75, true, 16), (76, false, 57)])
    (bcert := [(1252, false, 17), (1253, false, 17), (1254, false, 17), (1256, false, 17), (1257, false, 17), (1268, false, 17), (1270, false, 17), (1284, false, 17), (1285, false, 17), (1286, false, 17), (1288, false, 17), (1289, false, 17), (1316, false, 17), (1318, false, 17), (1332, false, 17), (1334, false, 17), (1380, false, 17), (1381, false, 17), (1382, false, 17), (1384, false, 17), (1385, false, 17), (1396, false, 17), (1398, false, 17), (1412, false, 17), (1413, false, 17), (1414, false, 17), (1416, false, 17), (1417, false, 17), (1444, false, 17), (1446, false, 17), (1460, false, 17), (1462, false, 17), (1508, false, 17), (1509, false, 17), (1510, false, 17), (1512, false, 17), (1513, false, 17), (1524, false, 17), (1526, false, 17), (1540, false, 17), (1541, false, 17), (1542, false, 17), (1544, false, 17), (1545, false, 17), (1572, false, 17), (1574, false, 17), (1588, false, 17), (1590, false, 17)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
