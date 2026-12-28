import ProofLab.Erdos1011N41S9A5L5R253J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t2_sparse3)
    (cert := [(0, true, 54), (1, true, 45), (2, true, 45), (3, true, 54), (4, true, 12), (5, true, 9), (6, true, 9), (7, true, 54), (8, true, 54), (9, true, 54), (10, true, 54), (11, true, 45), (12, true, 42), (13, true, 42), (17, true, 42), (20, true, 30), (21, true, 30), (34, true, 54), (35, true, 42), (36, true, 96), (37, true, 42), (38, true, 18), (39, true, 60), (40, true, 18), (41, true, 54), (43, true, 54), (45, true, 54), (47, true, 42), (49, true, 96), (50, true, 110), (51, true, 26), (52, true, 26), (53, true, 32), (54, true, 30), (55, true, 6), (62, true, 15), (63, true, 12), (64, true, 9), (65, true, 9), (66, true, 54), (67, true, 54), (68, true, 9), (69, true, 54), (84, true, 54), (86, true, 54), (87, true, 54), (88, false, 140), (90, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(502, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(502, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t2_sparse3)
    (cert := [(0, true, 42), (3, true, 30), (4, true, 17), (7, true, 34), (8, true, 34), (9, true, 34), (10, true, 34), (12, true, 17), (13, true, 17), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 17), (18, true, 4), (19, true, 4), (22, true, 8), (23, true, 8), (24, true, 6), (25, true, 2), (26, true, 8), (27, true, 8), (28, true, 2), (29, true, 6), (30, true, 8), (31, true, 8), (32, true, 4), (33, true, 4), (34, true, 34), (35, true, 17), (36, true, 51), (37, true, 17), (39, true, 42), (40, true, 9), (41, true, 34), (42, true, 8), (43, true, 34), (44, true, 8), (45, true, 34), (46, true, 8), (47, true, 17), (48, true, 25), (49, true, 26), (50, true, 49), (51, true, 19), (52, true, 15), (56, true, 25), (57, true, 42), (58, true, 16), (59, true, 48), (60, true, 8), (61, true, 8), (63, true, 17), (64, true, 42), (65, true, 42), (66, true, 42), (67, true, 42), (68, true, 42), (69, true, 34), (70, true, 8), (71, true, 8), (72, true, 8), (73, true, 8), (74, true, 8), (75, true, 8), (76, true, 8), (77, true, 8), (78, true, 8), (79, true, 8), (80, true, 8), (81, true, 8), (82, true, 8), (83, true, 8), (84, true, 34), (86, true, 34), (87, true, 34), (88, false, 49), (90, true, 97)])
    (bcert := [(1380, false, 8), (1381, false, 8), (1384, false, 8), (1385, false, 8), (1388, false, 8), (1396, false, 8), (1400, false, 8), (1412, false, 8), (1413, false, 8), (1416, false, 8), (1417, false, 8), (1428, false, 8), (1432, false, 8), (1444, false, 8), (1445, false, 8), (1448, false, 8), (1449, false, 8), (1460, false, 8), (1464, false, 8), (1476, false, 8), (1477, false, 8), (1480, false, 8), (1481, false, 8), (1492, false, 8), (1496, false, 8), (1508, false, 8), (1509, false, 8), (1512, false, 8), (1513, false, 8), (1516, false, 8), (1524, false, 8), (1528, false, 8), (1540, false, 8), (1541, false, 8), (1544, false, 8), (1545, false, 8), (1556, false, 8), (1560, false, 8), (1572, false, 8), (1573, false, 8), (1576, false, 8), (1577, false, 8), (1588, false, 8), (1592, false, 8), (1604, false, 8), (1605, false, 8), (1608, false, 8), (1620, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
