import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse5)
    (cert := [(0, true, 8), (1, true, 4), (2, true, 8), (3, true, 8), (4, true, 2), (5, true, 4), (6, true, 6), (7, true, 6), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 6), (13, true, 2), (14, true, 2), (15, true, 6), (19, true, 30), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 36), (24, true, 8), (25, true, 8), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 10), (32, true, 10), (33, true, 8), (34, true, 6), (35, true, 2), (36, true, 8), (37, true, 10), (38, true, 6), (39, true, 4), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 6), (45, true, 8), (46, true, 2), (47, true, 2), (48, true, 6), (49, true, 3), (50, true, 10), (51, true, 10), (52, true, 2), (53, true, 8), (54, true, 10), (55, true, 6), (56, true, 4), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, false, 36), (70, true, 16), (71, true, 12), (72, true, 14), (73, false, 30), (77, true, 6)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1286, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1348, false, 2), (1349, false, 2), (1350, false, 2), (1380, false, 2), (1381, false, 2), (1382, false, 2), (1384, false, 2), (1388, false, 2), (1390, false, 2), (1396, false, 2), (1398, false, 2), (1400, false, 2), (1412, false, 2), (1413, false, 2), (1414, false, 2), (1444, false, 2), (1445, false, 2), (1446, false, 2), (1476, false, 2), (1477, false, 2), (1478, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse5)
    (cert := [(16, true, 1), (17, true, 1), (18, true, 1), (36, true, 1), (71, true, 1), (75, false, 1), (76, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
