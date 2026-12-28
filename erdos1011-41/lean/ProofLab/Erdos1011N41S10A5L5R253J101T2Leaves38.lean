import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse38

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse38)
    (cert := [(0, true, 1), (1, true, 2), (2, true, 1), (3, true, 1), (4, true, 1), (6, true, 2), (7, true, 1), (8, true, 2), (9, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (36, true, 2), (37, true, 2), (38, true, 6), (39, true, 2), (40, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 4), (60, true, 4), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 4), (71, true, 2), (73, true, 2), (77, true, 1), (78, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 1), (113, true, 6), (115, false, 6), (116, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse38_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf77 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse38)
    (cert := [(0, true, 2), (5, true, 1), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 2), (14, true, 2), (15, true, 1), (16, true, 2), (17, true, 2), (18, true, 1), (19, true, 2), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (35, true, 1), (37, true, 1), (41, true, 1), (42, true, 36), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 2), (52, true, 2), (53, true, 2), (58, true, 1), (59, true, 37), (68, true, 1), (69, true, 2), (70, true, 1), (71, true, 1), (72, true, 37), (74, true, 1), (75, true, 1), (76, true, 1), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (84, true, 1), (85, true, 1), (86, true, 1), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 1), (91, true, 1), (92, true, 1), (93, true, 1), (94, true, 1), (95, true, 1), (96, true, 1), (97, true, 1), (98, true, 1), (99, true, 1), (100, true, 1), (101, true, 1), (102, true, 1), (103, true, 1), (104, true, 1), (105, true, 1), (106, true, 1), (107, true, 1), (108, true, 1), (109, true, 6), (111, true, 1), (113, true, 1), (114, true, 42), (115, true, 38), (116, false, 36)])
    (bcert := [(1126, false, 1), (1134, false, 1), (1142, false, 1), (1158, false, 1), (1190, false, 1), (1222, false, 1), (1254, false, 1), (1262, false, 1), (1270, false, 1), (1380, false, 1), (1381, false, 1), (1382, false, 1), (1384, false, 1), (1385, false, 1), (1388, false, 1), (1390, false, 1), (1396, false, 1), (1398, false, 1), (1412, false, 1), (1413, false, 1), (1414, false, 1), (1416, false, 1), (1417, false, 1), (1444, false, 1), (1445, false, 1), (1446, false, 1), (1448, false, 1), (1449, false, 1), (1476, false, 1), (1477, false, 1), (1478, false, 1), (1480, false, 1), (1481, false, 1), (1508, false, 1), (1510, false, 1), (1516, false, 1), (1518, false, 1), (1524, false, 1), (1526, false, 1), (1636, false, 1), (1637, false, 1), (1638, false, 1), (1640, false, 1), (1641, false, 1), (1644, false, 1), (1646, false, 1), (1652, false, 1), (1654, false, 1), (1668, false, 1), (1669, false, 1), (1670, false, 1), (1672, false, 1), (1673, false, 1), (1700, false, 1), (1701, false, 1), (1702, false, 1), (1704, false, 1), (1705, false, 1), (1732, false, 1), (1733, false, 1), (1734, false, 1), (1736, false, 1), (1737, false, 1), (1764, false, 1), (1766, false, 1), (1772, false, 1), (1774, false, 1), (1780, false, 1), (1782, false, 1), (1892, false, 1), (1893, false, 1), (1894, false, 1), (1896, false, 1), (1897, false, 1), (1900, false, 1), (1902, false, 1), (1908, false, 1), (1910, false, 1), (1924, false, 1), (1925, false, 1), (1926, false, 1), (1928, false, 1), (1929, false, 1), (1956, false, 1), (1957, false, 1), (1958, false, 1), (1960, false, 1), (1961, false, 1), (1988, false, 1), (1989, false, 1), (1990, false, 1), (1992, false, 1), (2020, false, 1), (2022, false, 1), (2028, false, 1), (2030, false, 1), (2036, false, 1), (2038, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse38_subset r hr


end ProofLab.Erdos1011N41
