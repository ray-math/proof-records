import ProofLab.Erdos1011N41S10A5L9R981J85T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R981J85t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R981J85t2_sparse1)
    (cert := [(0, true, 10), (1, true, 8), (2, true, 1), (3, true, 7), (4, true, 8), (5, true, 1), (6, true, 4), (7, true, 6), (9, true, 4), (10, true, 8), (12, true, 5), (13, true, 10), (14, true, 8), (15, true, 5), (16, true, 8), (18, true, 2), (19, true, 2), (21, true, 3), (22, true, 7), (24, true, 5), (27, true, 5), (31, true, 5), (34, true, 4), (35, true, 6), (36, true, 5), (38, true, 1), (39, true, 4), (40, true, 2), (41, true, 5), (44, true, 2), (45, true, 5), (46, true, 8), (47, true, 4), (48, true, 3), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (55, true, 5), (56, true, 8), (57, true, 5), (58, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 8), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 5), (94, true, 10), (96, true, 3), (97, true, 8), (98, true, 2), (122, true, 8), (123, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R981J85t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R981J85t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R981J85t2_sparse1)
    (cert := [(0, true, 450), (5, true, 411), (6, true, 246), (7, true, 450), (8, true, 108), (10, true, 270), (11, true, 450), (12, true, 269), (13, true, 450), (14, true, 270), (15, true, 142), (16, true, 270), (17, true, 270), (19, true, 124), (20, true, 24), (21, true, 394), (23, true, 42), (24, true, 197), (25, true, 120), (26, true, 42), (27, true, 197), (28, true, 42), (29, true, 36), (30, true, 6), (31, true, 181), (32, true, 16), (33, true, 57), (34, true, 411), (35, true, 54), (36, true, 126), (37, true, 450), (39, true, 197), (42, true, 13), (43, true, 184), (45, true, 197), (46, true, 407), (47, true, 184), (51, true, 54), (53, true, 270), (54, true, 900), (55, true, 197), (57, true, 197), (58, true, 197), (59, true, 15), (60, true, 223), (61, true, 184), (62, true, 184), (64, true, 54), (65, true, 180), (66, true, 180), (67, true, 180), (68, true, 111), (69, true, 180), (70, true, 90), (71, true, 90), (72, true, 150), (73, true, 180), (74, true, 180), (75, true, 111), (76, true, 111), (77, true, 111), (78, true, 117), (79, true, 9), (89, true, 54), (93, true, 197), (94, true, 450), (95, true, 56), (96, true, 342), (97, true, 270), (99, true, 42), (100, true, 84), (101, true, 24), (102, true, 78), (103, true, 15), (104, true, 54), (105, true, 15), (106, true, 54), (107, true, 69), (108, true, 108), (109, true, 69), (110, true, 69), (111, true, 69), (112, true, 84), (113, true, 54), (114, true, 54), (115, true, 15), (116, true, 15), (117, true, 30), (118, true, 69), (119, true, 39), (120, false, 900), (121, true, 270), (123, false, 450)])
    (bcert := [(1126, false, 30), (1132, false, 69), (1133, false, 69), (1134, false, 15), (1142, false, 30), (1156, false, 69), (1157, false, 69), (1158, false, 15), (1160, false, 69), (1161, false, 69), (1164, false, 54), (1165, false, 54), (1190, false, 30), (1196, false, 69), (1197, false, 69), (1206, false, 30), (1254, false, 30), (1260, false, 69), (1262, false, 15), (1284, false, 69), (1286, false, 15), (1292, false, 54), (1382, false, 30), (1388, false, 69), (1390, false, 15), (1412, false, 69), (1414, false, 15), (1420, false, 54), (1638, false, 30), (1644, false, 69), (1646, false, 15), (1668, false, 69), (1670, false, 15), (1676, false, 54), (1766, false, 30), (1772, false, 69), (1774, false, 15), (1796, false, 69), (1798, false, 15), (1804, false, 54), (1894, false, 30), (1900, false, 69), (1902, false, 15), (1924, false, 69), (1926, false, 15), (1932, false, 54)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R981J85t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
