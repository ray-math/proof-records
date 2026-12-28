import ProofLab.Erdos1011N41S10A5L9R981J85T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R981J85t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R981J85t2_sparse3)
    (cert := [(0, true, 36), (1, true, 33), (2, true, 18), (3, true, 36), (4, true, 18), (5, true, 32), (6, true, 36), (8, true, 13), (9, true, 18), (10, true, 18), (11, true, 10), (12, true, 28), (15, true, 14), (16, true, 6), (18, true, 14), (19, true, 4), (20, true, 10), (21, true, 3), (22, true, 33), (23, true, 6), (25, true, 3), (27, true, 14), (28, true, 18), (29, true, 1), (30, true, 13), (32, true, 14), (34, true, 29), (35, true, 13), (37, true, 6), (38, true, 18), (39, true, 54), (41, true, 14), (44, true, 14), (45, true, 14), (47, true, 3), (48, true, 16), (49, true, 13), (50, true, 13), (55, true, 6), (60, true, 18), (63, true, 18), (65, true, 18), (66, true, 9), (67, true, 18), (69, true, 18), (70, true, 12), (71, true, 18), (73, true, 18), (75, true, 9), (76, true, 9), (77, true, 9), (78, true, 9), (79, true, 3), (80, true, 36), (89, true, 6), (93, true, 14), (94, true, 36), (95, true, 8), (96, true, 36), (97, true, 18), (98, true, 12), (99, true, 6), (100, true, 3), (101, true, 6), (102, true, 3), (103, true, 6), (104, true, 9), (105, true, 12), (106, true, 9), (107, true, 9), (108, true, 9), (109, true, 12), (112, true, 6), (114, true, 6), (115, true, 3), (116, true, 3), (118, true, 6), (119, true, 9), (122, true, 3), (123, false, 54), (124, true, 18), (125, true, 18), (126, true, 36)])
    (bcert := [(1126, false, 6), (1132, false, 9), (1133, false, 9), (1134, false, 3), (1142, false, 6), (1156, false, 9), (1157, false, 9), (1158, false, 3), (1160, false, 9), (1161, false, 9), (1164, false, 6), (1165, false, 6), (1190, false, 6), (1196, false, 9), (1197, false, 9), (1206, false, 6), (1254, false, 6), (1260, false, 9), (1262, false, 3), (1284, false, 9), (1286, false, 3), (1292, false, 6), (1382, false, 6), (1388, false, 9), (1390, false, 3), (1412, false, 9), (1414, false, 3), (1420, false, 6), (1638, false, 6), (1644, false, 9), (1646, false, 3), (1668, false, 9), (1670, false, 3), (1676, false, 6), (1766, false, 6), (1772, false, 9), (1774, false, 3), (1796, false, 9), (1798, false, 3), (1804, false, 6), (1894, false, 6), (1900, false, 9), (1902, false, 3), (1924, false, 9), (1926, false, 3), (1932, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R981J85t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R981J85t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R981J85t2_sparse3)
    (cert := [(0, true, 5), (1, true, 5), (3, true, 1), (5, true, 1), (6, true, 4), (7, true, 1), (8, true, 3), (9, true, 2), (10, true, 4), (11, true, 3), (13, true, 4), (14, true, 1), (15, true, 1), (17, true, 2), (20, true, 2), (21, true, 1), (22, true, 2), (23, true, 2), (24, true, 2), (26, true, 2), (30, true, 2), (31, true, 2), (33, true, 1), (34, true, 1), (35, true, 3), (36, true, 1), (40, true, 1), (42, true, 2), (43, true, 15), (44, true, 2), (46, true, 2), (48, true, 4), (49, true, 2), (51, true, 15), (52, true, 1), (53, true, 1), (54, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (61, true, 1), (62, true, 1), (64, true, 1), (68, true, 1), (69, true, 1), (72, true, 1), (74, true, 1), (78, true, 1), (81, true, 1), (82, true, 2), (83, true, 3), (84, true, 1), (85, true, 3), (86, true, 1), (87, true, 2), (88, true, 3), (89, true, 1), (90, true, 3), (91, true, 1), (92, true, 3), (93, true, 2), (94, true, 5), (95, true, 4), (96, true, 4), (97, true, 1), (98, true, 3), (100, true, 1), (109, true, 1), (110, true, 1), (111, true, 1), (112, true, 1), (113, true, 1), (114, true, 1), (115, true, 1), (116, true, 1), (117, true, 1), (119, true, 1), (120, true, 1), (121, true, 1), (123, true, 1), (124, false, 15), (125, false, 15)])
    (bcert := [(1126, false, 2), (1132, false, 2), (1133, false, 2), (1134, false, 1), (1142, false, 2), (1156, false, 2), (1157, false, 2), (1158, false, 1), (1160, false, 2), (1161, false, 2), (1164, false, 1), (1165, false, 1), (1190, false, 2), (1196, false, 2), (1197, false, 1), (1198, false, 1), (1206, false, 1), (1254, false, 2), (1260, false, 2), (1262, false, 1), (1284, false, 2), (1286, false, 1), (1292, false, 1), (1382, false, 2), (1388, false, 2), (1390, false, 1), (1412, false, 2), (1414, false, 1), (1420, false, 1), (1446, false, 1), (1452, false, 1), (1638, false, 2), (1644, false, 2), (1645, false, 1), (1646, false, 1), (1654, false, 1), (1668, false, 2), (1669, false, 1), (1670, false, 1), (1672, false, 1), (1673, false, 1), (1676, false, 1), (1702, false, 1), (1708, false, 1), (1766, false, 2), (1772, false, 2), (1774, false, 1), (1796, false, 2), (1798, false, 1), (1804, false, 1), (1894, false, 2), (1900, false, 2), (1902, false, 1), (1924, false, 2), (1926, false, 1), (1932, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R981J85t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
