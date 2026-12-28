import ProofLab.Erdos1011N41S10A5L9R981J85T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R981J85t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R981J85t2_sparse2)
    (cert := [(0, true, 270), (1, true, 132), (2, true, 180), (3, true, 132), (4, true, 14), (5, true, 270), (6, true, 180), (7, true, 119), (8, true, 270), (9, true, 180), (10, true, 180), (11, true, 143), (12, true, 180), (13, true, 90), (15, true, 74), (16, true, 24), (17, true, 138), (18, true, 116), (19, true, 77), (21, true, 50), (23, true, 127), (24, true, 127), (26, true, 24), (27, true, 119), (28, true, 66), (29, true, 196), (30, true, 180), (31, true, 47), (32, true, 80), (33, true, 360), (34, true, 42), (35, true, 127), (37, true, 90), (38, true, 127), (39, true, 204), (40, true, 124), (41, true, 53), (42, true, 42), (43, true, 42), (44, true, 42), (45, true, 6), (46, true, 36), (47, true, 180), (48, true, 360), (49, true, 127), (50, true, 127), (51, true, 127), (52, true, 24), (54, true, 119), (55, true, 119), (56, true, 143), (57, true, 24), (59, true, 90), (60, true, 90), (62, true, 66), (64, true, 90), (65, true, 90), (67, true, 90), (69, true, 66), (71, true, 90), (72, true, 66), (73, true, 36), (74, true, 30), (76, true, 90), (78, true, 66), (80, true, 90), (81, true, 127), (82, true, 270), (84, true, 154), (85, true, 180), (86, true, 42), (87, true, 24), (88, true, 24), (89, true, 24), (90, true, 48), (91, true, 24), (92, true, 24), (93, true, 24), (94, true, 48), (95, true, 24), (96, true, 24), (97, true, 24), (98, true, 24), (100, true, 24), (101, true, 24), (103, true, 24), (104, false, 360), (105, true, 180), (106, false, 360), (107, true, 180)])
    (bcert := [(1126, false, 24), (1132, false, 24), (1133, false, 24), (1134, false, 24), (1142, false, 24), (1190, false, 24), (1196, false, 24), (1197, false, 24), (1198, false, 24), (1206, false, 24), (1254, false, 24), (1260, false, 24), (1262, false, 24), (1382, false, 24), (1388, false, 24), (1390, false, 24), (1638, false, 24), (1644, false, 24), (1646, false, 24), (1766, false, 24), (1772, false, 24), (1774, false, 24), (1894, false, 24), (1900, false, 24), (1902, false, 24)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R981J85t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R981J85t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 981 85 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R981J85t2_sparse2)
    (cert := [(0, true, 18), (4, true, 18), (5, true, 18), (7, true, 18), (8, true, 18), (11, true, 9), (14, true, 18), (15, true, 10), (17, true, 10), (20, true, 1), (21, true, 4), (22, true, 5), (25, true, 5), (27, true, 12), (28, true, 3), (32, true, 5), (35, true, 3), (36, true, 2), (38, true, 5), (39, true, 9), (40, true, 4), (41, true, 2), (48, true, 81), (49, true, 5), (50, true, 5), (51, true, 5), (53, true, 3), (54, true, 4), (55, true, 4), (56, true, 4), (58, true, 108), (59, true, 18), (61, true, 18), (63, true, 9), (64, true, 18), (66, true, 9), (68, true, 18), (70, true, 9), (71, true, 18), (75, true, 9), (77, true, 18), (79, true, 9), (80, true, 18), (81, true, 5), (82, true, 18), (83, true, 8), (84, true, 18), (87, true, 18), (93, true, 9), (94, true, 9), (95, true, 9), (97, true, 9), (98, true, 9), (99, true, 9), (100, true, 9), (101, true, 9), (102, true, 9), (104, false, 81), (107, false, 108)])
    (bcert := [(1126, false, 9), (1132, false, 18), (1133, false, 18), (1134, false, 9), (1142, false, 9), (1156, false, 9), (1157, false, 9), (1160, false, 9), (1161, false, 9), (1164, false, 9), (1165, false, 9), (1190, false, 9), (1196, false, 18), (1197, false, 18), (1198, false, 9), (1206, false, 9), (1254, false, 9), (1260, false, 18), (1261, false, 9), (1262, false, 9), (1284, false, 9), (1292, false, 9), (1382, false, 9), (1388, false, 18), (1390, false, 9), (1412, false, 9), (1420, false, 9), (1452, false, 9), (1638, false, 9), (1644, false, 18), (1645, false, 9), (1646, false, 9), (1668, false, 9), (1676, false, 9), (1708, false, 9), (1709, false, 9), (1766, false, 9), (1772, false, 18), (1773, false, 9), (1774, false, 9), (1796, false, 9), (1804, false, 9), (1894, false, 9), (1900, false, 18), (1902, false, 9), (1924, false, 9), (1932, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R981J85t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
