import ProofLab.Erdos1011N41S9A5L5R125J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t2_sparse2)
    (cert := [(2, true, 30), (4, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 10), (10, true, 10), (12, true, 10), (13, true, 12), (14, true, 28), (15, true, 10), (16, true, 20), (17, true, 20), (24, true, 30), (27, true, 30), (28, true, 30), (29, true, 10), (30, true, 28), (32, true, 12), (33, true, 120), (37, true, 40), (49, true, 30), (54, true, 16), (55, true, 24), (56, true, 8), (57, true, 26), (58, true, 38), (60, true, 14), (62, true, 40), (64, true, 70), (69, true, 30), (75, true, 30), (81, true, 30), (83, true, 30), (86, true, 30), (87, true, 5), (89, true, 10), (90, true, 30), (91, true, 30), (92, true, 30), (94, true, 30), (95, true, 30), (111, true, 30), (112, true, 30), (113, false, 130)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t2_sparse2)
    (cert := [(0, true, 214), (1, true, 200), (3, true, 74), (5, true, 140), (6, true, 274), (7, true, 200), (8, true, 200), (11, true, 60), (14, true, 200), (16, true, 126), (17, true, 74), (18, true, 60), (19, true, 40), (20, true, 20), (21, true, 60), (22, true, 60), (23, true, 60), (25, true, 200), (26, true, 60), (27, true, 200), (28, true, 200), (31, true, 156), (32, true, 44), (34, true, 274), (35, true, 148), (36, true, 52), (38, true, 1930), (39, true, 60), (40, true, 35), (41, true, 35), (42, true, 60), (43, true, 35), (44, true, 35), (45, true, 60), (46, true, 60), (47, true, 60), (48, true, 260), (50, true, 35), (51, true, 35), (52, true, 60), (53, true, 74), (54, true, 126), (57, true, 296), (59, true, 104), (61, true, 200), (63, true, 52), (65, true, 348), (66, true, 60), (67, true, 60), (68, true, 60), (69, true, 260), (70, true, 35), (71, true, 35), (72, true, 60), (73, true, 60), (74, true, 60), (75, true, 80), (76, true, 100), (77, true, 80), (78, true, 35), (79, true, 35), (80, true, 60), (82, true, 260), (84, true, 260), (85, true, 260), (88, true, 60), (89, true, 40), (90, true, 348), (91, true, 348), (92, true, 274), (93, true, 274), (94, true, 348), (95, true, 200), (96, true, 109), (97, true, 35), (98, true, 35), (99, true, 35), (100, true, 35), (101, true, 35), (102, true, 35), (103, true, 35), (104, true, 35), (105, true, 35), (106, true, 35), (107, true, 35), (108, true, 35), (109, true, 74), (110, true, 74), (111, true, 200), (112, true, 200), (113, true, 274), (114, false, 1930)])
    (bcert := [(1126, false, 74), (1134, false, 74), (1142, false, 74), (1158, false, 74), (1190, false, 74), (1222, false, 74), (1252, false, 109), (1253, false, 109), (1254, false, 74), (1256, false, 109), (1257, false, 35), (1260, false, 109), (1261, false, 35), (1262, false, 74), (1268, false, 109), (1270, false, 74), (1272, false, 109), (1284, false, 109), (1285, false, 109), (1286, false, 74), (1288, false, 35), (1289, false, 35), (1292, false, 35), (1293, false, 35), (1300, false, 35), (1304, false, 35), (1316, false, 109), (1317, false, 109), (1318, false, 74), (1320, false, 35), (1321, false, 35), (1324, false, 35), (1325, false, 35), (1332, false, 35), (1336, false, 35), (1348, false, 109), (1349, false, 109), (1350, false, 74), (1352, false, 35), (1353, false, 35), (1356, false, 35), (1357, false, 35), (1364, false, 35), (1368, false, 35), (1380, false, 74), (1381, false, 74), (1382, false, 39), (1384, false, 74), (1388, false, 74), (1390, false, 39), (1396, false, 74), (1398, false, 39), (1400, false, 74), (1412, false, 74), (1413, false, 74), (1414, false, 39), (1444, false, 74), (1445, false, 74), (1446, false, 39), (1476, false, 74), (1477, false, 74), (1478, false, 39), (1508, false, 74), (1509, false, 74), (1510, false, 39), (1512, false, 74), (1516, false, 74), (1518, false, 39), (1524, false, 74), (1526, false, 39), (1528, false, 74), (1540, false, 74), (1541, false, 74), (1542, false, 39), (1572, false, 74), (1573, false, 74), (1574, false, 39), (1604, false, 74), (1605, false, 74), (1606, false, 39)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
