import ProofLab.Erdos1011N41S10A5L9R471J85T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t3_sparse2)
    (cert := [(0, true, 88), (2, true, 34), (4, true, 10), (7, true, 14), (11, true, 86), (12, true, 20), (13, true, 16), (14, true, 60), (17, true, 88), (18, true, 14), (19, true, 60), (21, true, 88), (22, true, 66), (23, true, 8), (25, true, 78), (26, true, 20), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 14), (31, true, 8), (32, true, 24), (33, true, 102), (34, true, 28), (35, true, 558), (37, true, 22), (39, true, 126), (40, true, 14), (41, true, 6), (42, true, 6), (43, true, 4), (44, true, 24), (45, true, 68), (46, true, 68), (47, true, 102), (49, true, 8), (50, true, 102), (52, true, 14), (53, true, 6), (54, true, 88), (56, true, 88), (57, true, 60), (58, true, 66), (62, true, 6), (64, true, 88), (65, true, 38), (66, true, 6), (67, true, 6), (68, true, 102), (70, true, 24), (71, true, 14), (74, true, 26), (75, true, 6), (77, true, 102), (78, true, 60), (79, true, 66), (80, true, 14), (81, true, 128), (83, true, 2), (84, true, 22), (86, true, 260), (87, true, 44), (88, true, 90), (89, true, 8), (90, true, 14), (91, true, 14), (92, true, 14), (93, true, 63), (94, true, 44), (95, true, 74), (96, true, 68), (97, true, 60), (98, true, 14), (99, true, 8), (100, true, 20), (101, true, 8), (102, true, 22), (103, true, 6), (104, true, 6), (105, true, 14), (106, true, 6), (107, true, 20), (108, true, 6), (109, true, 6), (110, true, 6), (111, true, 14), (112, true, 6), (113, true, 14), (114, true, 2), (115, true, 2), (116, true, 22), (117, true, 8), (118, true, 8), (119, true, 8), (120, true, 14), (121, true, 14), (122, true, 14), (123, true, 6), (124, true, 8), (125, true, 14), (126, true, 8), (127, true, 6), (128, true, 14), (129, false, 20), (130, true, 68), (131, true, 68), (132, true, 8), (134, false, 558)])
    (bcert := [(142, false, 48), (622, false, 24), (646, false, 24), (654, false, 76), (780, false, 226), (782, false, 24), (1132, false, 8), (1133, false, 8), (1134, false, 8), (1156, false, 6), (1157, false, 6), (1158, false, 6), (1160, false, 6), (1196, false, 8), (1198, false, 8), (1260, false, 8), (1261, false, 8), (1262, false, 8), (1284, false, 6), (1285, false, 6), (1286, false, 6), (1288, false, 6), (1388, false, 8), (1390, false, 8), (1412, false, 6), (1414, false, 6), (1636, false, 14), (1637, false, 14), (1638, false, 14), (1640, false, 14), (1644, false, 8), (1645, false, 2), (1646, false, 8), (1652, false, 14), (1654, false, 8), (1656, false, 14), (1668, false, 6), (1670, false, 6), (1700, false, 14), (1702, false, 6), (1704, false, 14), (1716, false, 14), (1720, false, 14), (1764, false, 14), (1765, false, 8), (1766, false, 14), (1768, false, 8), (1772, false, 8), (1773, false, 2), (1774, false, 8), (1780, false, 8), (1782, false, 8), (1784, false, 8), (1796, false, 6), (1798, false, 6), (1892, false, 14), (1894, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t3_sparse2)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 6), (5, true, 28), (6, true, 6), (8, true, 6), (9, true, 4), (10, true, 2), (11, true, 6), (14, true, 6), (15, true, 28), (16, true, 6), (17, true, 6), (19, true, 6), (20, true, 28), (21, true, 6), (24, true, 6), (33, true, 6), (36, true, 6), (38, true, 6), (45, true, 6), (46, true, 6), (48, true, 6), (49, true, 6), (51, true, 6), (55, true, 2), (56, true, 10), (58, true, 6), (59, true, 26), (60, true, 28), (61, true, 28), (63, true, 6), (69, true, 6), (72, true, 4), (73, true, 8), (76, true, 22), (79, true, 6), (82, true, 6), (85, true, 12), (87, true, 6), (93, true, 3), (94, true, 6), (95, true, 6), (96, true, 6), (97, true, 6), (130, true, 6), (131, true, 6), (132, true, 6), (133, true, 82), (134, true, 6), (135, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_subset r hr


end ProofLab.Erdos1011N41
