import ProofLab.Erdos1011N41S9A5L7R255J149T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t2_sparse7)
    (cert := [(0, true, 1260), (1, true, 862), (2, true, 1260), (3, true, 274), (4, true, 158), (5, true, 312), (6, true, 1230), (7, true, 588), (8, true, 1020), (9, true, 256), (10, true, 892), (11, true, 240), (12, true, 128), (13, true, 98), (14, true, 128), (15, true, 960), (16, true, 142), (17, true, 862), (18, true, 142), (19, true, 240), (20, true, 142), (21, true, 158), (22, true, 98), (23, true, 158), (24, true, 158), (25, true, 98), (26, true, 256), (27, true, 98), (28, true, 1118), (29, true, 560), (30, true, 256), (31, true, 560), (32, true, 258), (33, true, 1148), (34, true, 560), (35, true, 258), (36, true, 58), (37, true, 200), (38, true, 142), (39, true, 58), (40, true, 200), (41, true, 906), (42, true, 258), (43, true, 258), (44, true, 258), (45, true, 98), (46, true, 1216), (47, true, 862), (48, true, 44), (49, true, 44), (50, true, 142), (51, true, 44), (52, true, 30), (53, true, 30), (54, true, 30), (55, true, 94), (56, true, 34), (57, true, 129), (58, true, 302), (59, true, 1230), (60, true, 1162), (61, true, 1162), (62, true, 1132), (63, true, 862), (64, true, 128), (65, true, 142), (66, true, 98), (67, true, 44), (68, true, 44), (69, true, 142), (70, true, 44), (71, true, 30), (72, true, 30), (73, true, 30), (74, true, 128), (75, true, 128), (76, true, 128), (77, true, 14), (78, true, 98), (79, true, 30), (80, true, 960), (81, true, 1118), (82, true, 256), (83, true, 1148), (84, true, 862), (85, true, 1216), (86, true, 346)])
    (bcert := [(1380, false, 128), (1381, false, 128), (1382, false, 128), (1384, false, 128), (1385, false, 128), (1388, false, 128), (1390, false, 128), (1396, false, 128), (1397, false, 128), (1398, false, 30), (1400, false, 128), (1401, false, 128), (1412, false, 128), (1413, false, 84), (1416, false, 84), (1417, false, 84), (1444, false, 128), (1448, false, 30), (1460, false, 30), (1464, false, 30), (1508, false, 128), (1509, false, 128), (1510, false, 98), (1512, false, 128), (1513, false, 128), (1516, false, 98), (1518, false, 98), (1524, false, 128), (1525, false, 128), (1528, false, 128), (1529, false, 128), (1540, false, 84), (1541, false, 84), (1544, false, 84), (1545, false, 84), (1572, false, 128), (1576, false, 30), (1588, false, 30), (1592, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
