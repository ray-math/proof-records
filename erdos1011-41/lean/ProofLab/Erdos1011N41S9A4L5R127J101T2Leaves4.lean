import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse4)
    (cert := [(0, true, 8), (2, true, 4), (3, true, 8), (4, true, 8), (5, true, 6), (7, true, 6), (8, true, 6), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 6), (14, true, 2), (15, true, 2), (16, true, 6), (17, true, 14), (18, true, 6), (19, true, 6), (21, true, 6), (22, true, 18), (23, true, 6), (24, true, 8), (25, true, 10), (27, true, 24), (29, true, 6), (30, true, 10), (32, true, 6), (34, true, 6), (36, true, 6), (37, true, 10), (38, true, 8), (39, true, 2), (40, true, 4), (41, true, 2), (42, true, 8), (43, true, 8), (44, true, 10), (45, true, 6), (47, true, 8), (48, true, 2), (50, true, 2), (51, true, 6), (54, true, 8), (56, true, 2), (57, true, 2), (58, true, 6), (59, true, 3), (60, true, 4), (61, true, 10), (62, true, 8), (63, true, 8), (64, true, 10), (65, true, 6), (66, true, 4), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, false, 18), (80, true, 18), (81, true, 20), (82, true, 4), (83, false, 14), (87, false, 24), (88, false, 10), (89, true, 6)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1286, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1348, false, 2), (1349, false, 2), (1350, false, 2), (1380, false, 2), (1381, false, 2), (1382, false, 2), (1384, false, 2), (1388, false, 2), (1390, false, 2), (1396, false, 2), (1398, false, 2), (1400, false, 2), (1412, false, 2), (1413, false, 2), (1414, false, 2), (1444, false, 2), (1445, false, 2), (1446, false, 2), (1476, false, 2), (1477, false, 2), (1478, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse4)
    (cert := [(0, true, 8), (1, true, 4), (3, true, 8), (4, true, 8), (5, true, 4), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 6), (14, true, 2), (15, true, 2), (16, true, 6), (17, true, 24), (18, true, 6), (19, true, 4), (20, true, 2), (21, true, 6), (22, true, 20), (24, true, 8), (25, true, 10), (26, true, 8), (27, true, 22), (28, true, 6), (31, true, 6), (32, true, 6), (33, true, 6), (35, true, 6), (37, true, 10), (38, true, 8), (39, true, 4), (40, true, 2), (41, true, 2), (42, true, 8), (44, true, 10), (46, true, 6), (47, true, 8), (48, true, 2), (49, true, 2), (51, true, 6), (52, true, 2), (53, true, 6), (55, true, 2), (57, true, 2), (58, true, 6), (59, true, 3), (60, true, 4), (61, true, 10), (62, true, 8), (63, true, 8), (64, true, 10), (65, true, 2), (66, true, 4), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, false, 20), (80, true, 26), (81, true, 12), (82, true, 4), (83, false, 24), (87, false, 22), (88, true, 6)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1286, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1348, false, 2), (1349, false, 2), (1350, false, 2), (1380, false, 2), (1381, false, 2), (1382, false, 2), (1384, false, 2), (1388, false, 2), (1390, false, 2), (1396, false, 2), (1398, false, 2), (1400, false, 2), (1412, false, 2), (1413, false, 2), (1414, false, 2), (1444, false, 2), (1445, false, 2), (1446, false, 2), (1476, false, 2), (1477, false, 2), (1478, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
