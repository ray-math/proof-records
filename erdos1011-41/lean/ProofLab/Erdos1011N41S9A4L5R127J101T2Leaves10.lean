import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse10)
    (cert := [(20, true, 1), (24, true, 1), (25, true, 1), (47, true, 1), (87, true, 1), (91, false, 1), (92, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse10)
    (cert := [(0, true, 954), (1, true, 272), (2, true, 732), (3, true, 600), (4, true, 98), (5, true, 8), (6, true, 196), (7, true, 68), (8, true, 264), (9, true, 8), (10, true, 264), (11, true, 192), (12, true, 72), (13, true, 279), (14, true, 8), (15, true, 4), (16, true, 260), (17, true, 264), (18, true, 279), (19, true, 8), (21, true, 468), (22, true, 724), (23, true, 558), (26, true, 558), (27, true, 279), (28, true, 460), (29, true, 732), (30, true, 8), (31, true, 279), (32, true, 279), (33, true, 1494), (34, true, 724), (35, true, 996), (36, true, 279), (37, true, 8), (38, true, 279), (39, true, 8), (40, true, 279), (41, true, 230), (42, true, 49), (43, true, 996), (44, true, 287), (45, true, 460), (46, true, 132), (48, true, 724), (49, true, 996), (50, true, 279), (51, true, 181), (52, true, 98), (53, true, 132), (54, true, 132), (55, true, 279), (56, true, 279), (57, true, 132), (58, true, 132), (59, true, 279), (60, true, 49), (61, true, 181), (62, true, 1086), (63, true, 807), (64, true, 962), (65, true, 962), (66, true, 1094), (67, true, 460), (68, true, 396), (69, true, 8), (70, true, 8), (71, true, 8), (72, true, 8), (73, true, 8), (74, true, 132), (75, true, 132), (76, true, 132), (77, true, 132), (78, true, 132), (79, true, 132), (80, true, 132), (81, true, 132), (82, true, 264), (83, true, 132), (84, true, 8), (85, false, 1494), (86, true, 1720), (87, true, 1260), (88, true, 536), (89, true, 558), (90, true, 1192), (91, true, 1750)])
    (bcert := [(1252, false, 264), (1253, false, 264), (1254, false, 264), (1256, false, 264), (1257, false, 124), (1260, false, 264), (1262, false, 264), (1268, false, 264), (1270, false, 264), (1272, false, 132), (1284, false, 264), (1285, false, 256), (1286, false, 264), (1288, false, 132), (1289, false, 124), (1316, false, 264), (1317, false, 256), (1318, false, 264), (1320, false, 132), (1321, false, 124), (1348, false, 264), (1349, false, 256), (1350, false, 264), (1352, false, 132), (1380, false, 264), (1381, false, 264), (1382, false, 264), (1384, false, 264), (1385, false, 124), (1388, false, 264), (1390, false, 264), (1396, false, 264), (1398, false, 264), (1400, false, 132), (1412, false, 264), (1413, false, 256), (1414, false, 264), (1416, false, 132), (1417, false, 124), (1444, false, 264), (1445, false, 256), (1446, false, 264), (1448, false, 132), (1449, false, 124), (1476, false, 264), (1477, false, 256), (1478, false, 264), (1480, false, 132), (1508, false, 132), (1509, false, 132), (1510, false, 132), (1512, false, 132), (1516, false, 132), (1518, false, 132), (1524, false, 132), (1526, false, 132), (1540, false, 132), (1541, false, 124), (1542, false, 132), (1572, false, 132), (1573, false, 124), (1574, false, 132), (1604, false, 132)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
