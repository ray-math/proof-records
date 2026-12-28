import ProofLab.Erdos1011N41S10A5L9R477J85T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse4)
    (cert := [(1, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (7, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 3), (20, true, 2), (21, true, 2), (22, true, 4), (25, true, 1), (28, true, 1), (29, true, 1), (35, true, 1), (40, true, 1), (45, true, 2), (47, true, 2), (48, true, 2), (49, true, 1), (51, true, 8), (53, true, 2), (54, true, 2), (55, true, 1), (57, true, 1), (58, true, 2), (59, true, 2), (61, true, 2), (63, true, 2), (64, true, 2), (65, true, 4), (67, true, 1), (74, true, 1), (76, true, 1), (77, true, 1), (78, true, 1), (82, true, 1), (87, true, 1), (89, true, 2), (91, true, 1), (98, true, 1), (100, true, 2), (101, true, 1), (103, true, 2), (146, false, 2), (147, true, 2), (148, true, 2), (149, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse4)
    (cert := [(0, true, 754), (2, true, 224), (3, true, 173), (6, true, 839), (8, true, 118), (9, true, 209), (10, true, 398), (11, true, 754), (12, true, 275), (15, true, 775), (16, true, 680), (17, true, 447), (18, true, 3192), (19, true, 595), (20, true, 542), (21, true, 807), (22, true, 3086), (23, true, 53), (24, true, 32), (25, true, 271), (26, true, 106), (27, true, 53), (30, true, 106), (31, true, 138), (32, true, 106), (33, true, 106), (34, true, 106), (35, true, 141), (36, true, 130), (37, true, 106), (38, true, 85), (39, true, 106), (40, true, 271), (41, true, 106), (42, true, 648), (43, true, 74), (44, true, 21), (45, true, 2438), (46, true, 106), (47, true, 542), (48, true, 542), (50, true, 271), (52, true, 542), (54, true, 106), (55, true, 271), (56, true, 32), (57, true, 256), (58, true, 557), (60, true, 32), (62, true, 68), (63, true, 38), (66, true, 542), (67, true, 271), (68, true, 106), (69, true, 32), (70, true, 106), (71, true, 106), (72, true, 51), (73, true, 55), (74, true, 271), (75, true, 53), (77, true, 330), (78, true, 483), (79, true, 53), (80, true, 159), (81, true, 85), (82, true, 221), (83, true, 50), (84, true, 106), (85, true, 159), (86, true, 106), (87, true, 271), (88, true, 221), (90, true, 265), (91, true, 327), (92, true, 106), (93, true, 53), (94, true, 53), (95, true, 106), (96, true, 159), (97, true, 106), (99, true, 271), (100, true, 860), (101, true, 754), (102, true, 860), (103, true, 542), (104, true, 106), (105, true, 53), (106, true, 32), (107, true, 53), (108, true, 106), (109, true, 106), (110, true, 85), (111, true, 106), (112, true, 106), (113, true, 21), (114, true, 106), (115, true, 106), (116, true, 32), (117, true, 32), (118, true, 106), (119, true, 106), (120, true, 32), (121, true, 106), (122, true, 106), (123, true, 106), (124, true, 53), (125, true, 53), (126, true, 159), (127, true, 85), (128, true, 106), (129, true, 159), (130, true, 106), (131, true, 106), (132, true, 53), (133, true, 53), (134, true, 106), (135, true, 159), (136, true, 106), (137, true, 53), (138, true, 53), (139, true, 53), (140, true, 53), (141, true, 53), (142, true, 32), (143, true, 21), (144, true, 106), (145, true, 648), (146, false, 2438), (147, true, 542), (148, true, 542), (149, true, 542)])
    (bcert := [(1126, false, 53), (1134, false, 53), (1142, false, 53), (1156, false, 53), (1157, false, 53), (1160, false, 53), (1164, false, 53), (1190, false, 53), (1198, false, 32), (1254, false, 53), (1262, false, 53), (1284, false, 53), (1292, false, 53), (1382, false, 53), (1390, false, 53), (1412, false, 53), (1420, false, 53), (1636, false, 106), (1637, false, 106), (1638, false, 53), (1640, false, 106), (1644, false, 106), (1645, false, 74), (1646, false, 53), (1652, false, 106), (1653, false, 106), (1668, false, 53), (1676, false, 53), (1700, false, 106), (1704, false, 106), (1708, false, 74), (1764, false, 106), (1766, false, 53), (1772, false, 106), (1774, false, 53), (1796, false, 53), (1804, false, 53), (1892, false, 106), (1894, false, 53), (1900, false, 106), (1902, false, 53), (1924, false, 53), (1932, false, 53)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse4_subset r hr


end ProofLab.Erdos1011N41
