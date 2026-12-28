import ProofLab.Erdos1011N41S10A5L9R981J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R981J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R981J85t2_sparse0)
    (cert := [(0, true, 18), (1, true, 6), (2, true, 2), (5, true, 9), (7, true, 9), (9, true, 9), (10, true, 16), (12, true, 16), (14, true, 4), (15, true, 4), (16, true, 8), (18, true, 8), (20, true, 1), (22, true, 9), (23, true, 10), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 2), (29, true, 6), (31, true, 8), (34, true, 13), (35, true, 5), (36, true, 6), (39, true, 51), (40, true, 36), (42, true, 8), (43, true, 99), (45, true, 1), (46, true, 7), (48, true, 8), (49, true, 17), (50, true, 7), (53, true, 9), (55, true, 9), (56, true, 9), (58, true, 3), (59, true, 9), (61, true, 9), (64, true, 9), (66, true, 9), (67, true, 9), (68, true, 9), (69, true, 9), (71, true, 9), (73, true, 9), (75, true, 9), (77, true, 9), (79, true, 3), (80, true, 9), (82, true, 9), (86, true, 9), (89, true, 9), (93, true, 9), (97, true, 9), (98, true, 8), (99, true, 18), (100, true, 9), (101, true, 9), (103, true, 15), (107, true, 3), (108, true, 3), (114, true, 6), (115, true, 6), (116, true, 3), (118, true, 6), (120, true, 9), (121, true, 3), (123, false, 36), (124, false, 51), (125, false, 99)])
    (bcert := [(1126, false, 9), (1132, false, 9), (1133, false, 9), (1134, false, 3), (1142, false, 9), (1156, false, 12), (1157, false, 12), (1158, false, 6), (1160, false, 12), (1161, false, 12), (1164, false, 6), (1165, false, 6), (1190, false, 9), (1196, false, 9), (1254, false, 9), (1260, false, 9), (1261, false, 3), (1262, false, 3), (1284, false, 12), (1285, false, 6), (1286, false, 6), (1288, false, 6), (1289, false, 6), (1292, false, 6), (1382, false, 9), (1388, false, 9), (1390, false, 3), (1412, false, 12), (1414, false, 6), (1420, false, 6), (1446, false, 9), (1452, false, 6), (1638, false, 9), (1644, false, 9), (1645, false, 6), (1646, false, 3), (1654, false, 9), (1668, false, 12), (1669, false, 9), (1670, false, 6), (1672, false, 9), (1673, false, 9), (1676, false, 6), (1677, false, 3), (1702, false, 9), (1708, false, 6), (1766, false, 9), (1772, false, 9), (1774, false, 3), (1796, false, 12), (1797, false, 3), (1798, false, 6), (1800, false, 3), (1801, false, 3), (1804, false, 6), (1894, false, 9), (1900, false, 9), (1902, false, 3), (1924, false, 12), (1926, false, 6), (1932, false, 6), (1958, false, 9), (1964, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R981J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R981J85t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R981J85t2_sparse0)
    (cert := [(0, true, 30), (1, true, 10), (2, true, 30), (3, true, 6), (4, true, 18), (5, true, 24), (6, true, 8), (7, true, 12), (8, true, 24), (10, true, 20), (11, true, 24), (13, true, 2), (15, true, 13), (16, true, 13), (17, true, 12), (18, true, 1), (19, true, 6), (21, true, 14), (22, true, 18), (24, true, 7), (26, true, 13), (28, true, 13), (30, true, 6), (32, true, 13), (33, true, 4), (35, true, 18), (36, true, 15), (37, true, 2), (38, true, 3), (39, true, 12), (40, true, 105), (41, true, 13), (44, true, 6), (46, true, 13), (47, true, 13), (49, true, 11), (50, true, 14), (51, true, 14), (52, true, 78), (54, true, 6), (55, true, 6), (57, true, 6), (60, true, 6), (62, true, 6), (63, true, 6), (65, true, 6), (67, true, 6), (68, true, 6), (69, true, 6), (70, true, 6), (72, true, 6), (74, true, 6), (76, true, 6), (78, true, 6), (80, true, 18), (81, true, 6), (83, true, 12), (84, true, 6), (85, true, 18), (87, true, 9), (88, true, 12), (89, true, 18), (90, true, 3), (91, true, 3), (92, true, 3), (94, true, 18), (95, true, 6), (96, true, 18), (98, true, 13), (99, true, 30), (101, true, 22), (102, true, 6), (103, true, 15), (104, true, 6), (105, true, 6), (106, true, 3), (108, true, 6), (109, true, 6), (110, true, 9), (111, true, 3), (112, true, 6), (113, true, 6), (114, true, 3), (115, true, 6), (116, true, 6), (117, true, 6), (118, true, 6), (119, true, 3), (120, true, 6), (122, true, 3), (123, false, 105), (124, false, 12), (125, true, 6), (126, false, 78)])
    (bcert := [(1126, false, 12), (1132, false, 9), (1133, false, 9), (1134, false, 6), (1142, false, 12), (1156, false, 9), (1157, false, 9), (1158, false, 6), (1160, false, 9), (1161, false, 9), (1164, false, 3), (1165, false, 3), (1190, false, 12), (1196, false, 9), (1197, false, 3), (1198, false, 3), (1206, false, 6), (1254, false, 12), (1260, false, 9), (1262, false, 6), (1284, false, 9), (1286, false, 6), (1292, false, 3), (1382, false, 12), (1388, false, 9), (1390, false, 6), (1412, false, 9), (1414, false, 6), (1420, false, 3), (1446, false, 6), (1638, false, 12), (1644, false, 9), (1645, false, 6), (1646, false, 6), (1654, false, 6), (1668, false, 9), (1669, false, 6), (1670, false, 6), (1672, false, 6), (1673, false, 6), (1676, false, 3), (1702, false, 6), (1708, false, 6), (1766, false, 12), (1772, false, 9), (1774, false, 6), (1796, false, 9), (1798, false, 6), (1804, false, 3), (1894, false, 12), (1900, false, 9), (1902, false, 6), (1924, false, 9), (1926, false, 6), (1932, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R981J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
