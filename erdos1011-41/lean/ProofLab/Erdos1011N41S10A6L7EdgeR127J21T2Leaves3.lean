import ProofLab.Erdos1011N41S10A6L7EdgeR127J21T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R127J21t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse3)
    (cert := [(0, true, 1638), (1, true, 714), (2, true, 714), (4, true, 924), (5, true, 714), (8, true, 210), (9, true, 1638), (11, true, 714), (12, true, 1638), (14, true, 714), (17, true, 1638), (18, true, 378), (19, true, 1638), (20, true, 1638), (21, true, 1638), (22, true, 616), (23, true, 308), (24, true, 98), (25, true, 98), (26, true, 98), (27, true, 98), (28, true, 98), (29, true, 98), (30, true, 98), (31, true, 98), (32, true, 546), (33, true, 546), (35, true, 354), (36, true, 546), (37, true, 322), (38, true, 224), (39, true, 98), (40, true, 98), (41, true, 98), (42, true, 98), (43, true, 714), (44, true, 1638), (45, true, 1638), (46, true, 714), (47, true, 18438), (49, true, 924), (50, true, 924), (51, true, 924), (52, true, 924), (53, true, 714), (54, true, 714), (55, true, 546), (56, true, 546), (57, true, 354), (58, true, 546), (60, true, 546), (61, true, 924), (62, true, 924), (63, true, 924), (64, true, 924), (65, true, 546), (66, true, 546), (67, true, 348), (68, true, 6), (69, true, 546), (72, true, 546), (73, true, 924), (74, true, 924), (75, true, 924), (76, true, 924), (77, true, 1092), (78, true, 546), (80, true, 354), (82, true, 1092), (83, true, 546), (84, true, 354), (85, true, 6), (86, true, 348), (87, true, 714), (88, true, 18), (89, true, 714), (90, true, 546), (91, true, 1092), (95, true, 1638), (96, true, 924), (97, true, 924), (98, true, 924), (99, true, 924), (100, true, 177), (101, true, 369), (103, true, 1638), (104, true, 714), (105, true, 98), (106, true, 826), (107, true, 826), (108, true, 826), (109, true, 826), (110, true, 826), (111, true, 826), (112, true, 826), (113, true, 826), (114, true, 826), (115, true, 826), (116, true, 826), (117, true, 826), (118, true, 826), (119, true, 826), (120, true, 826), (121, true, 826), (122, true, 826), (123, true, 826), (124, true, 826), (125, true, 714), (128, true, 3276), (129, true, 714), (130, true, 1428), (131, false, 18438)])
    (bcert := [(1252, false, 826), (1253, false, 826), (1254, false, 826), (1256, false, 826), (1257, false, 826), (1260, false, 826), (1261, false, 826), (1262, false, 826), (1268, false, 826), (1269, false, 826), (1270, false, 826), (1272, false, 826), (1273, false, 826), (1284, false, 826), (1285, false, 826), (1286, false, 826), (1288, false, 826), (1289, false, 826), (1292, false, 826), (1293, false, 826), (1294, false, 826), (1316, false, 826), (1318, false, 826), (1324, false, 826), (1326, false, 826), (1380, false, 826), (1381, false, 826), (1382, false, 826), (1384, false, 826), (1385, false, 826), (1388, false, 826), (1389, false, 826), (1390, false, 826), (1396, false, 826), (1397, false, 826), (1398, false, 826), (1400, false, 826), (1401, false, 826), (1412, false, 826), (1413, false, 826), (1414, false, 826), (1416, false, 826), (1417, false, 826), (1420, false, 826), (1421, false, 826), (1422, false, 826), (1444, false, 826), (1446, false, 826), (1452, false, 826), (1454, false, 826), (1508, false, 826), (1509, false, 826), (1510, false, 826), (1512, false, 826), (1513, false, 826), (1516, false, 826), (1517, false, 826), (1518, false, 826), (1524, false, 826), (1525, false, 826), (1526, false, 826), (1528, false, 826), (1529, false, 826), (1540, false, 826), (1541, false, 826), (1542, false, 826), (1544, false, 826), (1545, false, 826), (1548, false, 826), (1549, false, 826), (1550, false, 826), (1572, false, 826), (1574, false, 826), (1580, false, 826), (1582, false, 826)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R127J21t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse3)
    (cert := [(0, true, 28), (2, true, 28), (3, true, 28), (6, true, 28), (7, true, 28), (9, true, 28), (10, true, 28), (13, true, 28), (15, true, 14), (16, true, 14), (19, true, 28), (20, true, 28), (21, true, 28), (32, true, 7), (33, true, 7), (34, true, 10), (35, true, 2), (36, true, 7), (38, true, 7), (43, true, 28), (44, true, 28), (45, true, 28), (46, true, 28), (48, true, 28), (53, true, 28), (54, true, 28), (55, true, 7), (56, true, 7), (57, true, 12), (58, true, 7), (59, true, 7), (65, true, 7), (66, true, 7), (67, true, 12), (70, true, 7), (71, true, 7), (77, true, 21), (78, true, 14), (79, true, 2), (80, true, 6), (81, true, 4), (82, true, 21), (83, true, 14), (84, true, 12), (86, true, 12), (87, true, 26), (89, true, 14), (91, true, 14), (92, true, 21), (93, true, 21), (94, true, 14), (100, true, 6), (101, true, 1), (102, true, 7), (104, true, 28), (125, true, 28), (128, true, 56), (129, true, 28), (130, true, 56), (131, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
