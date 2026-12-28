import ProofLab.Erdos1011N41S10A5L5R495J229T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R495J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R495J229t2_sparse0)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (8, true, 10), (10, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (19, true, 10), (20, true, 20), (21, true, 15), (29, true, 10), (31, true, 10), (32, true, 10), (34, true, 10), (35, true, 10), (39, true, 10), (41, true, 15), (63, true, 20), (64, true, 15), (65, true, 200), (67, true, 15), (68, true, 5), (69, true, 5), (70, true, 18), (71, true, 23), (72, true, 4), (76, true, 30), (79, true, 30), (83, true, 30), (85, true, 30), (88, true, 30), (90, true, 30), (92, true, 30), (93, true, 30), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 15), (100, true, 18), (101, true, 9), (102, true, 18), (103, true, 23), (104, true, 33), (105, true, 20), (119, true, 15), (130, true, 10), (155, false, 20), (156, false, 200)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R495J229t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R495J229t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R495J229t2_sparse0)
    (cert := [(0, true, 2073), (4, true, 533), (5, true, 705), (6, true, 770), (7, true, 770), (9, true, 2030), (11, true, 1540), (12, true, 1050), (13, true, 1341), (14, true, 1019), (15, true, 1336), (16, true, 70), (17, true, 70), (18, true, 70), (21, true, 770), (22, true, 43), (23, true, 43), (24, true, 43), (25, true, 38), (26, true, 5), (27, true, 43), (28, true, 43), (30, true, 924), (33, true, 43), (36, true, 199), (37, true, 521), (38, true, 204), (40, true, 43), (41, true, 770), (42, true, 43), (43, true, 43), (44, true, 43), (45, true, 43), (46, true, 43), (47, true, 43), (48, true, 43), (49, true, 22), (50, true, 21), (51, true, 43), (52, true, 43), (53, true, 43), (54, true, 43), (55, true, 43), (56, true, 43), (57, true, 11), (58, true, 32), (59, true, 43), (60, true, 43), (61, true, 43), (62, true, 43), (63, true, 3631), (64, true, 770), (66, true, 1540), (67, true, 770), (70, true, 813), (71, true, 108), (72, true, 1389), (73, true, 490), (74, true, 490), (75, true, 924), (77, true, 463), (78, true, 27), (80, true, 924), (81, true, 490), (82, true, 924), (84, true, 490), (86, true, 924), (87, true, 924), (89, true, 490), (91, true, 924), (92, true, 924), (94, true, 616), (95, true, 308), (96, true, 616), (98, true, 308), (99, true, 770), (100, true, 813), (101, true, 684), (102, true, 813), (104, true, 1540), (106, true, 490), (107, true, 490), (108, true, 490), (109, true, 490), (110, true, 490), (111, true, 490), (112, true, 490), (113, true, 490), (114, true, 490), (115, true, 490), (116, true, 490), (117, true, 490), (118, true, 490), (119, true, 154), (120, true, 616), (121, true, 2073), (122, true, 2073), (123, true, 1149), (124, true, 2073), (125, true, 2073), (126, true, 2073), (127, true, 2073), (128, true, 2073), (129, true, 2073), (130, true, 1540), (131, true, 1023), (132, true, 490), (133, true, 490), (134, true, 490), (135, true, 490), (136, true, 490), (137, true, 490), (138, true, 490), (139, true, 490), (140, true, 490), (141, true, 490), (142, true, 490), (143, true, 490), (144, true, 490), (145, true, 490), (146, true, 490), (147, true, 490), (148, true, 490), (149, true, 490), (150, true, 490), (151, true, 533), (152, true, 490), (153, true, 490), (154, true, 43), (155, false, 3631), (156, true, 1540)])
    (bcert := [(1140, false, 490), (1142, false, 490), (1144, false, 490), (1172, false, 490), (1176, false, 490), (1204, false, 490), (1208, false, 490), (1236, false, 490), (1240, false, 490), (1268, false, 490), (1272, false, 490), (1300, false, 490), (1304, false, 490), (1332, false, 490), (1336, false, 490), (1364, false, 490), (1368, false, 490), (1396, false, 490), (1398, false, 490), (1636, false, 533), (1637, false, 533), (1638, false, 533), (1640, false, 533), (1641, false, 533), (1644, false, 533), (1646, false, 533), (1668, false, 533), (1669, false, 533), (1670, false, 43), (1672, false, 533), (1673, false, 533), (1700, false, 533), (1701, false, 533), (1702, false, 43), (1704, false, 533), (1705, false, 533), (1732, false, 533), (1733, false, 533), (1734, false, 43), (1736, false, 533), (1737, false, 533), (1764, false, 533), (1765, false, 533), (1766, false, 43), (1768, false, 533), (1769, false, 533), (1796, false, 533), (1797, false, 533), (1798, false, 43), (1800, false, 533), (1801, false, 533), (1828, false, 533), (1829, false, 533), (1830, false, 43), (1832, false, 533), (1833, false, 533), (1860, false, 533), (1861, false, 533), (1862, false, 43), (1864, false, 533), (1892, false, 533), (1893, false, 43), (1894, false, 533), (1896, false, 43), (1897, false, 43), (1900, false, 533), (1902, false, 533), (1924, false, 43), (1925, false, 43), (1926, false, 43), (1928, false, 43), (1929, false, 43), (1956, false, 43), (1957, false, 43), (1958, false, 43), (1960, false, 43), (1961, false, 43), (1988, false, 43), (1989, false, 43), (1990, false, 43), (1992, false, 43), (2020, false, 43), (2021, false, 43), (2022, false, 43), (2024, false, 43), (2025, false, 43), (2052, false, 43), (2053, false, 43), (2054, false, 43), (2056, false, 43), (2084, false, 43), (2085, false, 43), (2086, false, 43), (2088, false, 43), (2116, false, 43)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R495J229t2_sparse0_subset r hr


end ProofLab.Erdos1011N41
