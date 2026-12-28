import ProofLab.Erdos1011N41S10A5L7R447J405T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t2_sparse4)
    (cert := [(0, true, 21744), (1, true, 1494), (2, true, 25794), (3, true, 8820), (4, true, 14094), (5, true, 25794), (6, true, 24408), (7, true, 21744), (8, true, 12897), (9, true, 4050), (10, true, 1386), (11, true, 8847), (12, true, 8847), (13, true, 936), (14, true, 4050), (15, true, 4050), (16, true, 1386), (17, true, 882), (18, true, 3168), (19, true, 1386), (20, true, 3060), (21, true, 2376), (22, true, 1386), (23, true, 936), (24, true, 936), (25, true, 936), (26, true, 936), (27, true, 4050), (28, true, 4050), (29, true, 1386), (30, true, 4050), (31, true, 1386), (32, true, 5436), (33, true, 1386), (34, true, 936), (35, true, 936), (36, true, 936), (37, true, 936), (38, true, 4050), (39, true, 4465), (41, true, 4050), (42, true, 1386), (45, true, 3942), (46, true, 108), (47, true, 1386), (48, true, 5436), (49, true, 1386), (50, true, 21744), (51, true, 936), (52, true, 17279), (53, true, 21744), (54, true, 936), (55, true, 936), (56, true, 936), (57, true, 4465), (58, true, 17694), (59, true, 8847), (60, true, 17694), (61, true, 8847), (62, true, 8847), (63, true, 4050), (64, true, 14283), (65, true, 12258), (66, true, 10233), (67, true, 14283), (68, true, 2025), (69, true, 10233), (70, true, 7461), (71, true, 2664), (72, true, 2664), (73, true, 4465), (74, true, 4050), (75, true, 4050), (76, true, 1206), (77, true, 2844), (78, true, 2664), (79, true, 2664), (80, true, 2664), (81, true, 2664), (82, true, 4465), (83, true, 2664), (84, true, 4465), (85, true, 4050), (86, true, 4050), (87, true, 4050), (88, true, 2664), (89, true, 2664), (90, true, 2664), (91, true, 2664), (92, true, 4465), (93, true, 4465), (94, true, 2664), (95, true, 332), (96, true, 4133), (97, true, 4299), (98, true, 166), (99, true, 4050), (100, true, 1314), (101, true, 1350), (102, true, 4465), (103, true, 378), (104, true, 2286), (105, true, 4465), (106, true, 4465), (107, true, 4382), (108, true, 17279), (109, true, 21744), (110, true, 21744), (111, true, 25794), (112, true, 25794), (113, true, 25794), (114, true, 25794), (115, true, 25794), (116, true, 17694), (117, true, 5778), (118, true, 936), (119, true, 936), (120, true, 936), (121, true, 936), (122, true, 936), (123, true, 936), (124, true, 936), (125, true, 936), (126, true, 936), (127, true, 936), (128, true, 936), (129, true, 936), (130, true, 936), (131, true, 4050), (132, true, 2664), (133, true, 2664), (134, true, 4050), (135, true, 4050), (136, true, 4050), (137, true, 2664), (138, true, 2664), (139, true, 2664), (140, true, 2664), (141, true, 2664), (142, true, 4050), (143, true, 4050), (144, true, 4050), (145, true, 2664), (146, true, 2664), (147, true, 2664), (148, true, 2664), (149, true, 2664), (150, true, 4050), (151, true, 2664), (152, true, 2664), (153, true, 4050), (154, true, 1728), (155, true, 2664), (156, true, 1386), (157, true, 4050), (160, true, 21744), (161, true, 17694), (162, true, 39023), (163, true, 17694)])
    (bcert := [(1188, false, 1728), (1190, false, 1728), (1192, false, 1728), (1196, false, 1728), (1198, false, 1728), (1204, false, 1728), (1208, false, 1728), (1316, false, 1728), (1320, false, 1728), (1332, false, 1728), (1336, false, 1728), (1444, false, 1728), (1448, false, 1728), (1460, false, 1728), (1464, false, 1728), (1572, false, 1728), (1576, false, 1728), (1588, false, 1728), (1592, false, 1728), (1636, false, 4050), (1637, false, 4050), (1638, false, 4050), (1640, false, 4050), (1644, false, 4050), (1645, false, 1386), (1646, false, 4050), (1652, false, 4050), (1654, false, 1386), (1656, false, 4050), (1668, false, 4050), (1670, false, 4050), (1676, false, 4050), (1678, false, 4050), (1764, false, 4050), (1766, false, 1386), (1768, false, 4050), (1772, false, 1386), (1774, false, 1386), (1780, false, 4050), (1782, false, 1386), (1784, false, 4050), (1892, false, 4050), (1894, false, 1386), (1896, false, 4050), (1900, false, 1386), (1902, false, 1386), (1908, false, 4050), (1910, false, 1386), (1912, false, 4050), (2020, false, 4050), (2022, false, 1386), (2024, false, 4050), (2028, false, 1386), (2030, false, 1386), (2036, false, 4050), (2038, false, 1386), (2040, false, 4050)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t2_sparse4)
    (cert := [(40, true, 1), (43, true, 1), (44, true, 1), (115, true, 1), (158, false, 1), (159, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
