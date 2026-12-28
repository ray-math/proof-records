import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse3)
    (cert := [(0, true, 5), (2, true, 1), (3, true, 5), (4, true, 5), (5, true, 2), (6, true, 5), (7, true, 2), (9, true, 3), (11, true, 3), (13, true, 1), (14, true, 2), (15, true, 1), (16, true, 2), (17, true, 2), (18, true, 3), (20, true, 3), (22, true, 1), (23, true, 1), (24, true, 6), (25, true, 2), (26, true, 1), (27, true, 1), (28, true, 2), (29, true, 7), (30, true, 10), (31, true, 5), (32, true, 8), (33, true, 4), (34, true, 2), (36, true, 16), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 8), (41, true, 8), (42, true, 5), (43, true, 2), (44, true, 1), (45, true, 2), (46, true, 5), (47, true, 5), (48, true, 2), (50, true, 5), (51, true, 3), (52, true, 3), (53, true, 2), (54, true, 5), (55, true, 3), (56, true, 3), (57, true, 2), (58, true, 1), (59, true, 8), (60, true, 8), (61, true, 5), (62, true, 5), (63, true, 6), (64, true, 2), (65, true, 6), (66, true, 3), (67, true, 3), (68, true, 3), (69, true, 3), (70, true, 3), (71, true, 3), (72, true, 3), (73, true, 3), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 3), (78, false, 7), (79, true, 13), (80, true, 8), (81, true, 14), (82, false, 6), (86, false, 4), (87, false, 16), (88, false, 10), (89, false, 10)])
    (bcert := [(1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1260, false, 3), (1262, false, 3), (1268, false, 3), (1270, false, 3), (1272, false, 3), (1284, false, 3), (1285, false, 3), (1286, false, 3), (1316, false, 3), (1317, false, 3), (1318, false, 3), (1348, false, 3), (1349, false, 3), (1350, false, 3), (1380, false, 3), (1381, false, 3), (1382, false, 3), (1384, false, 3), (1388, false, 3), (1390, false, 3), (1396, false, 3), (1398, false, 3), (1400, false, 3), (1412, false, 3), (1413, false, 3), (1414, false, 3), (1444, false, 3), (1445, false, 3), (1446, false, 3), (1476, false, 3), (1477, false, 3), (1478, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse3)
    (cert := [(0, true, 5), (1, true, 3), (3, true, 2), (4, true, 5), (5, true, 1), (6, true, 5), (7, true, 3), (8, true, 4), (10, true, 1), (12, true, 1), (13, true, 1), (15, true, 1), (17, true, 4), (19, true, 1), (21, true, 1), (22, true, 4), (24, true, 5), (25, true, 4), (26, true, 4), (28, true, 4), (29, true, 5), (30, true, 5), (31, true, 5), (32, true, 6), (34, true, 2), (35, true, 2), (36, true, 22), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 6), (41, true, 6), (42, true, 5), (43, true, 4), (44, true, 1), (46, true, 5), (47, true, 5), (48, true, 4), (49, true, 3), (50, true, 2), (51, true, 1), (52, true, 1), (53, true, 4), (54, true, 5), (55, true, 1), (56, true, 1), (57, true, 4), (58, true, 2), (59, true, 6), (60, true, 6), (61, true, 5), (62, true, 5), (63, true, 2), (64, true, 4), (65, true, 2), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (77, true, 1), (78, false, 5), (79, true, 11), (80, true, 6), (81, true, 8), (82, false, 5), (87, false, 22), (88, false, 5), (89, true, 4)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1286, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1348, false, 1), (1349, false, 1), (1350, false, 1), (1380, false, 1), (1381, false, 1), (1382, false, 1), (1384, false, 1), (1388, false, 1), (1390, false, 1), (1396, false, 1), (1398, false, 1), (1400, false, 1), (1412, false, 1), (1413, false, 1), (1414, false, 1), (1444, false, 1), (1445, false, 1), (1446, false, 1), (1476, false, 1), (1477, false, 1), (1478, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
