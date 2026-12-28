import ProofLab.Erdos1011N41S10A6L5StarR511J229T2Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t2_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t2_sparse17)
    (cert := [(1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 2), (8, true, 18), (11, true, 18), (24, true, 18), (86, true, 16), (93, true, 16), (94, true, 16), (95, true, 14), (96, true, 16), (97, true, 14), (99, true, 18), (100, true, 18), (101, true, 18), (102, true, 18), (103, true, 18), (104, true, 36), (107, true, 16), (108, true, 16), (109, true, 16), (110, true, 14), (112, true, 10), (113, true, 2), (114, true, 2), (115, true, 4), (116, true, 2), (117, true, 8), (118, true, 14), (119, true, 4), (120, true, 4), (121, true, 4), (122, true, 2), (123, true, 2), (124, true, 12), (125, true, 2), (126, true, 2), (127, true, 14), (128, true, 16), (129, true, 16), (130, true, 16), (131, true, 7), (133, true, 2), (135, true, 18), (136, true, 18), (137, true, 18), (140, true, 18), (141, true, 18), (142, true, 18), (143, true, 18), (150, true, 18), (151, true, 18), (152, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t2_sparse17_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t2_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t2_sparse17)
    (cert := [(0, true, 106), (1, true, 63), (3, true, 35), (4, true, 100), (5, true, 98), (6, true, 98), (7, true, 98), (8, true, 70), (9, true, 21), (10, true, 28), (11, true, 77), (12, true, 7), (13, true, 7), (14, true, 7), (15, true, 7), (16, true, 7), (17, true, 7), (18, true, 7), (19, true, 7), (20, true, 7), (21, true, 7), (22, true, 7), (23, true, 7), (25, true, 7), (26, true, 7), (27, true, 6), (28, true, 3), (29, true, 5), (30, true, 4), (31, true, 2), (32, true, 6), (33, true, 7), (34, true, 7), (35, true, 7), (36, true, 7), (37, true, 7), (38, true, 7), (39, true, 4), (40, true, 2), (41, true, 6), (42, true, 7), (43, true, 7), (44, true, 7), (45, true, 7), (46, true, 7), (47, true, 7), (48, true, 4), (49, true, 2), (50, true, 6), (51, true, 7), (52, true, 7), (53, true, 7), (54, true, 7), (55, true, 7), (56, true, 7), (57, true, 4), (58, true, 2), (59, true, 6), (60, true, 7), (61, true, 7), (62, true, 7), (63, true, 7), (64, true, 7), (65, true, 7), (66, true, 4), (67, true, 2), (68, true, 6), (69, true, 7), (70, true, 7), (71, true, 7), (72, true, 7), (73, true, 7), (74, true, 7), (75, true, 4), (76, true, 2), (77, true, 6), (78, true, 7), (79, true, 7), (80, true, 7), (81, true, 7), (82, true, 7), (83, true, 7), (84, true, 4), (85, true, 2), (86, true, 6), (87, true, 7), (88, true, 7), (89, true, 7), (90, true, 7), (91, true, 7), (92, true, 7), (93, true, 98), (94, true, 21), (95, true, 98), (96, true, 98), (97, true, 84), (98, true, 14), (105, true, 77), (106, true, 21), (109, true, 98), (110, true, 84), (111, true, 14), (112, true, 14), (113, true, 84), (115, true, 7), (117, true, 91), (118, true, 63), (119, true, 21), (120, true, 28), (121, true, 42), (122, true, 7), (132, true, 49), (134, true, 45), (135, true, 108), (136, true, 108), (137, true, 110), (138, true, 110), (139, true, 75), (140, true, 112), (141, true, 112), (142, true, 112), (143, true, 98), (144, true, 7), (145, true, 5), (146, true, 3), (147, true, 4), (148, true, 2), (150, true, 98), (151, true, 102), (152, true, 98)])
    (bcert := [(620, false, 77), (884, false, 35), (1636, false, 7), (1637, false, 7), (1638, false, 7), (1640, false, 7), (1641, false, 1), (1644, false, 7), (1645, false, 4), (1646, false, 7), (1652, false, 7), (1654, false, 7), (1656, false, 2), (1668, false, 7), (1669, false, 3), (1670, false, 7), (1672, false, 5), (1673, false, 1), (1700, false, 7), (1701, false, 3), (1702, false, 7), (1704, false, 5), (1705, false, 1), (1732, false, 7), (1733, false, 3), (1734, false, 7), (1736, false, 5), (1737, false, 1), (1764, false, 7), (1765, false, 3), (1766, false, 7), (1768, false, 5), (1769, false, 1), (1796, false, 7), (1797, false, 3), (1798, false, 7), (1800, false, 5), (1801, false, 1), (1828, false, 7), (1829, false, 3), (1830, false, 7), (1832, false, 5), (1833, false, 1), (1860, false, 7), (1861, false, 3), (1862, false, 7), (1864, false, 5), (1865, false, 1), (1892, false, 7), (1893, false, 7), (1894, false, 7), (1896, false, 7), (1897, false, 1), (1900, false, 7), (1901, false, 4), (1902, false, 7), (1908, false, 7), (1910, false, 7), (1912, false, 2), (1924, false, 7), (1925, false, 3), (1926, false, 7), (1928, false, 5), (1929, false, 1), (1956, false, 7), (1957, false, 3), (1958, false, 7), (1960, false, 5), (1961, false, 1), (1988, false, 7), (1989, false, 3), (1990, false, 7), (1992, false, 5), (1993, false, 1), (2020, false, 7), (2021, false, 3), (2022, false, 7), (2024, false, 5), (2025, false, 1), (2052, false, 7), (2053, false, 3), (2054, false, 7), (2056, false, 5), (2057, false, 1), (2084, false, 7), (2085, false, 3), (2086, false, 7), (2088, false, 5), (2089, false, 1), (2116, false, 7), (2117, false, 3), (2118, false, 7), (2120, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t2_sparse17_subset r hr


end ProofLab.Erdos1011N41
