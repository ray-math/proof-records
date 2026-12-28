import ProofLab.Erdos1011N41S10A5L9R477J85T3Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse10)
    (cert := [(0, true, 358), (1, true, 360), (2, true, 76), (3, true, 254), (4, true, 362), (5, true, 360), (6, true, 12), (7, true, 258), (8, true, 362), (9, true, 272), (10, true, 266), (11, true, 2), (12, true, 131), (13, true, 4), (14, true, 4), (15, true, 92), (16, true, 4), (17, true, 92), (18, true, 4), (19, true, 56), (20, true, 32), (21, true, 131), (22, true, 88), (23, true, 92), (24, true, 78), (25, true, 12), (26, true, 131), (27, true, 4), (28, true, 354), (29, true, 352), (30, true, 266), (31, true, 4), (32, true, 2), (33, true, 266), (34, true, 262), (35, true, 262), (36, true, 131), (37, true, 262), (38, true, 4), (39, true, 131), (40, true, 20), (41, true, 11), (42, true, 362), (43, true, 262), (44, true, 88), (45, true, 14), (46, true, 117), (47, true, 88), (48, true, 92), (49, true, 88), (50, true, 88), (51, true, 36), (52, true, 56), (53, true, 92), (54, true, 78), (55, true, 10), (56, true, 92), (57, true, 131), (58, true, 90), (59, true, 25), (60, true, 98), (61, true, 270), (62, true, 90), (63, true, 20), (64, true, 74), (65, true, 90), (66, true, 131), (67, true, 2), (68, true, 131), (69, true, 94), (70, true, 76), (71, true, 223), (72, true, 4), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 131), (77, true, 358), (78, true, 358), (79, true, 362), (80, true, 262), (81, true, 88), (82, true, 4), (83, true, 2), (84, true, 4), (85, true, 4), (86, true, 2), (87, true, 4), (88, true, 2), (89, true, 4), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 2), (95, true, 2), (96, true, 6), (97, true, 2), (98, true, 2), (99, true, 4), (100, true, 2), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 2), (105, true, 2), (106, true, 2), (107, true, 2), (108, true, 2), (109, true, 4), (110, true, 266), (111, true, 266), (112, true, 262), (113, true, 262), (114, true, 262), (115, true, 706)])
    (bcert := [(1126, false, 2), (1134, false, 2), (1142, false, 2), (1156, false, 2), (1157, false, 2), (1160, false, 2), (1164, false, 2), (1190, false, 2), (1206, false, 2), (1254, false, 2), (1262, false, 2), (1284, false, 2), (1292, false, 2), (1382, false, 2), (1390, false, 2), (1412, false, 2), (1420, false, 2), (1636, false, 4), (1637, false, 4), (1638, false, 2), (1640, false, 4), (1644, false, 4), (1645, false, 4), (1646, false, 2), (1652, false, 4), (1656, false, 4), (1668, false, 2), (1676, false, 2), (1700, false, 4), (1704, false, 4), (1708, false, 4), (1716, false, 4), (1720, false, 4), (1764, false, 4), (1766, false, 2), (1772, false, 4), (1774, false, 2), (1796, false, 2), (1804, false, 2), (1892, false, 4), (1894, false, 2), (1900, false, 4), (1902, false, 2), (1924, false, 2), (1932, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse10_subset r hr


end ProofLab.Erdos1011N41
