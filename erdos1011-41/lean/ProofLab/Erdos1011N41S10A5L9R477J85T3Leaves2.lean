import ProofLab.Erdos1011N41S10A5L9R477J85T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse2)
    (cert := [(0, true, 6), (1, true, 6), (4, true, 5), (6, true, 11), (13, true, 11), (15, true, 11), (18, true, 11), (19, true, 11), (20, true, 11), (22, true, 22), (23, true, 11), (26, true, 5), (28, true, 11), (29, true, 11), (35, true, 5), (37, true, 4), (38, true, 1), (41, true, 11), (45, true, 11), (46, true, 99), (48, true, 5), (50, true, 22), (52, true, 11), (53, true, 11), (54, true, 5), (57, true, 4), (58, true, 11), (59, true, 1), (60, true, 11), (61, true, 22), (64, true, 11), (65, true, 11), (66, true, 11), (67, true, 11), (68, true, 22), (70, true, 44), (73, true, 5), (80, true, 5), (83, true, 3), (84, true, 1), (86, true, 11), (87, true, 6), (88, true, 6), (92, true, 5), (96, true, 5), (97, true, 10), (98, true, 11), (100, true, 6), (107, true, 5), (109, true, 6), (110, true, 11), (112, true, 22), (150, false, 11), (152, true, 11), (153, false, 99)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse2)
    (cert := [(0, true, 712), (2, true, 360), (3, true, 24), (5, true, 2), (7, true, 677), (8, true, 24), (9, true, 573), (10, true, 16), (11, true, 325), (12, true, 624), (13, true, 538), (14, true, 261), (15, true, 420), (16, true, 645), (17, true, 244), (18, true, 348), (19, true, 698), (21, true, 661), (22, true, 2626), (24, true, 16), (25, true, 210), (27, true, 102), (28, true, 84), (30, true, 118), (31, true, 88), (32, true, 102), (33, true, 88), (34, true, 88), (35, true, 210), (36, true, 67), (39, true, 210), (40, true, 190), (41, true, 2104), (42, true, 72), (43, true, 21), (44, true, 508), (45, true, 420), (47, true, 420), (49, true, 210), (51, true, 84), (53, true, 84), (55, true, 210), (56, true, 16), (58, true, 354), (60, true, 276), (62, true, 84), (63, true, 16), (64, true, 84), (66, true, 98), (69, true, 84), (71, true, 168), (72, true, 336), (74, true, 210), (75, true, 16), (76, true, 88), (77, true, 102), (78, true, 88), (79, true, 88), (80, true, 210), (81, true, 9), (82, true, 42), (85, true, 307), (87, true, 133), (88, true, 190), (89, true, 51), (90, true, 51), (91, true, 67), (92, true, 210), (93, true, 88), (94, true, 51), (95, true, 88), (96, true, 210), (99, true, 318), (100, true, 312), (101, true, 190), (102, true, 37), (103, true, 88), (104, true, 37), (105, true, 51), (106, true, 88), (107, true, 42), (108, true, 168), (110, true, 624), (111, true, 526), (112, true, 2714), (113, true, 420), (114, true, 102), (115, true, 16), (116, true, 102), (117, true, 67), (118, true, 190), (119, true, 21), (120, true, 16), (121, true, 16), (122, true, 14), (123, true, 16), (124, true, 88), (125, true, 102), (126, true, 88), (127, true, 88), (128, true, 51), (129, true, 51), (130, true, 51), (131, true, 67), (132, true, 88), (133, true, 51), (134, true, 88), (135, true, 190), (136, true, 37), (137, true, 88), (138, true, 37), (139, true, 51), (140, true, 88), (141, true, 51), (142, true, 51), (143, true, 37), (144, true, 51), (145, true, 14), (146, true, 51), (147, true, 16), (148, true, 88), (149, true, 35), (150, false, 2104), (151, true, 508), (152, true, 420), (153, true, 420)])
    (bcert := [(1126, false, 51), (1134, false, 51), (1142, false, 51), (1156, false, 51), (1157, false, 51), (1160, false, 51), (1161, false, 51), (1164, false, 51), (1190, false, 51), (1198, false, 16), (1206, false, 37), (1254, false, 51), (1262, false, 51), (1284, false, 51), (1292, false, 51), (1382, false, 51), (1390, false, 51), (1412, false, 51), (1420, false, 51), (1446, false, 14), (1636, false, 102), (1637, false, 102), (1638, false, 51), (1640, false, 102), (1641, false, 102), (1644, false, 102), (1645, false, 86), (1646, false, 51), (1652, false, 102), (1653, false, 14), (1656, false, 14), (1657, false, 14), (1668, false, 51), (1676, false, 51), (1700, false, 102), (1708, false, 86), (1716, false, 88), (1764, false, 102), (1766, false, 51), (1772, false, 102), (1774, false, 51), (1796, false, 51), (1804, false, 51), (1892, false, 102), (1894, false, 51), (1900, false, 102), (1902, false, 51), (1924, false, 51), (1932, false, 51), (1956, false, 14), (1964, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse2_subset r hr


end ProofLab.Erdos1011N41
