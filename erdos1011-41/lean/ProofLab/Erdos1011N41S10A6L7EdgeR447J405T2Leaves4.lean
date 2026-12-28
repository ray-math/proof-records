import ProofLab.Erdos1011N41S10A6L7EdgeR447J405T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R447J405t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse4)
    (cert := [(11, true, 1), (45, true, 1), (48, true, 1), (49, true, 1), (137, false, 1), (138, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R447J405t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse4)
    (cert := [(0, true, 308), (1, true, 67), (2, true, 190), (3, true, 124), (4, true, 327), (5, true, 16), (6, true, 178), (7, true, 292), (8, true, 194), (9, true, 261), (10, true, 229), (11, true, 327), (12, true, 210), (13, true, 210), (14, true, 19), (15, true, 66), (16, true, 105), (17, true, 105), (18, true, 19), (19, true, 19), (20, true, 5), (21, true, 61), (22, true, 19), (23, true, 66), (24, true, 59), (25, true, 26), (26, true, 66), (27, true, 19), (28, true, 19), (29, true, 66), (30, true, 19), (31, true, 66), (32, true, 85), (33, true, 48), (34, true, 18), (35, true, 19), (36, true, 35), (37, true, 19), (38, true, 66), (39, true, 19), (40, true, 21), (41, true, 45), (42, true, 85), (43, true, 43), (44, true, 23), (46, true, 229), (47, true, 229), (50, true, 35), (51, true, 679), (52, true, 105), (53, true, 105), (54, true, 105), (55, true, 19), (56, true, 171), (57, true, 144), (58, true, 151), (59, true, 164), (60, true, 20), (61, true, 190), (62, true, 32), (63, true, 35), (64, true, 19), (65, true, 19), (66, true, 19), (67, true, 32), (68, true, 32), (69, true, 32), (70, true, 32), (71, true, 35), (72, true, 35), (73, true, 19), (74, true, 19), (75, true, 19), (76, true, 32), (77, true, 32), (78, true, 32), (79, true, 32), (80, true, 35), (81, true, 35), (82, true, 35), (83, true, 35), (84, true, 245), (85, true, 19), (86, true, 19), (87, true, 19), (88, true, 32), (89, true, 35), (90, true, 10), (91, true, 22), (92, true, 32), (93, true, 35), (94, true, 32), (95, true, 175), (96, true, 70), (97, true, 35), (98, true, 70), (99, true, 308), (100, true, 308), (101, true, 308), (102, true, 327), (103, true, 327), (104, true, 327), (105, true, 327), (106, true, 210), (107, true, 130), (108, true, 19), (109, true, 32), (110, true, 19), (111, true, 19), (112, true, 19), (113, true, 32), (114, true, 32), (115, true, 32), (116, true, 32), (117, true, 19), (118, true, 19), (119, true, 19), (120, true, 32), (121, true, 32), (122, true, 32), (123, true, 32), (124, true, 19), (125, true, 19), (126, true, 19), (127, true, 32), (128, true, 32), (129, true, 32), (130, true, 32), (131, true, 98), (132, true, 32), (133, true, 32), (134, true, 66), (135, true, 19), (137, true, 458), (138, false, 679)])
    (bcert := [(1188, false, 32), (1190, false, 32), (1192, false, 32), (1196, false, 32), (1198, false, 32), (1204, false, 32), (1208, false, 32), (1316, false, 32), (1320, false, 32), (1332, false, 32), (1336, false, 32), (1444, false, 32), (1448, false, 32), (1460, false, 32), (1464, false, 32), (1572, false, 32), (1576, false, 32), (1588, false, 32), (1592, false, 32), (1636, false, 98), (1637, false, 98), (1638, false, 98), (1640, false, 98), (1641, false, 79), (1644, false, 98), (1645, false, 66), (1646, false, 98), (1652, false, 98), (1653, false, 79), (1654, false, 66), (1656, false, 98), (1657, false, 79), (1668, false, 98), (1670, false, 98), (1676, false, 98), (1678, false, 98), (1764, false, 98), (1765, false, 79), (1766, false, 66), (1768, false, 98), (1769, false, 79), (1772, false, 66), (1773, false, 47), (1774, false, 66), (1780, false, 98), (1781, false, 79), (1782, false, 66), (1784, false, 98), (1785, false, 79), (1892, false, 98), (1893, false, 79), (1894, false, 66), (1896, false, 98), (1897, false, 79), (1900, false, 66), (1901, false, 47), (1902, false, 66), (1908, false, 98), (1909, false, 79), (1910, false, 66), (1912, false, 98), (1913, false, 79), (2020, false, 98), (2021, false, 79), (2022, false, 66), (2024, false, 98), (2025, false, 79), (2028, false, 66), (2029, false, 47), (2030, false, 66), (2036, false, 98), (2037, false, 79), (2038, false, 66), (2040, false, 98), (2041, false, 79)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
