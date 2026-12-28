import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse6)
    (cert := [(0, true, 32), (3, true, 22), (4, true, 32), (5, true, 32), (6, true, 10), (7, true, 10), (9, true, 22), (10, true, 4), (11, true, 6), (12, true, 10), (13, true, 10), (14, true, 10), (16, true, 22), (17, true, 10), (18, true, 8), (19, true, 2), (20, true, 22), (26, true, 22), (27, true, 32), (28, true, 22), (29, true, 140), (31, true, 22), (32, true, 22), (33, true, 22), (34, true, 130), (35, true, 32), (36, true, 42), (38, true, 22), (39, true, 22), (40, true, 22), (41, true, 22), (42, true, 42), (44, true, 32), (45, true, 22), (47, true, 10), (49, true, 32), (50, true, 42), (51, true, 22), (52, true, 12), (53, true, 12), (54, true, 8), (55, true, 6), (56, true, 4), (57, true, 10), (59, true, 22), (61, true, 32), (62, true, 10), (63, true, 10), (64, true, 22), (65, true, 11), (66, true, 42), (67, true, 20), (68, true, 32), (69, true, 32), (70, true, 42), (71, true, 22), (72, true, 20), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, false, 130), (86, true, 74), (87, true, 52), (88, true, 20), (89, false, 140), (91, true, 76)])
    (bcert := [(1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1260, false, 10), (1262, false, 10), (1268, false, 10), (1270, false, 10), (1272, false, 10), (1284, false, 10), (1285, false, 10), (1286, false, 10), (1316, false, 10), (1317, false, 10), (1318, false, 10), (1348, false, 10), (1349, false, 10), (1350, false, 10), (1380, false, 10), (1381, false, 10), (1382, false, 10), (1384, false, 10), (1388, false, 10), (1390, false, 10), (1396, false, 10), (1398, false, 10), (1400, false, 10), (1412, false, 10), (1413, false, 10), (1414, false, 10), (1444, false, 10), (1445, false, 10), (1446, false, 10), (1476, false, 10), (1477, false, 10), (1478, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse6)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (5, true, 2), (8, true, 2), (9, true, 2), (15, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (29, true, 4), (30, true, 2), (32, true, 2), (33, true, 2), (34, true, 10), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (43, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (51, true, 2), (54, true, 2), (58, true, 2), (60, true, 2), (64, true, 2), (65, true, 1), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (85, false, 10), (86, true, 6), (89, false, 4), (90, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
