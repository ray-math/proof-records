import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse14)
    (cert := [(0, true, 8), (3, true, 2), (4, true, 4), (5, true, 8), (6, true, 5), (8, true, 8), (9, true, 1), (10, true, 7), (11, true, 6), (12, true, 6), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 6), (18, true, 2), (19, true, 2), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 6), (24, true, 28), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 1), (30, true, 43), (32, true, 1), (33, true, 1), (34, true, 8), (35, true, 9), (36, true, 7), (38, true, 6), (40, true, 6), (43, true, 6), (44, true, 6), (46, true, 7), (48, true, 8), (49, true, 6), (51, true, 1), (52, true, 2), (53, true, 2), (54, true, 5), (55, true, 2), (56, true, 2), (57, true, 4), (58, true, 2), (59, true, 8), (61, true, 2), (62, true, 2), (63, true, 6), (64, true, 8), (66, true, 2), (67, true, 2), (68, true, 6), (69, true, 1), (70, true, 2), (71, true, 10), (72, true, 10), (73, true, 8), (74, true, 8), (75, true, 4), (76, true, 2), (77, true, 4), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 6), (91, true, 24), (92, false, 28), (93, false, 43)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1286, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1348, false, 2), (1349, false, 2), (1350, false, 2), (1380, false, 2), (1381, false, 2), (1382, false, 2), (1384, false, 2), (1388, false, 2), (1390, false, 2), (1396, false, 2), (1398, false, 2), (1400, false, 2), (1412, false, 2), (1413, false, 2), (1414, false, 2), (1444, false, 2), (1445, false, 2), (1446, false, 2), (1476, false, 2), (1477, false, 2), (1478, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse14)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (17, true, 2), (23, true, 2), (24, true, 12), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (31, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 8), (39, true, 2), (41, true, 2), (42, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (50, true, 2), (54, true, 2), (58, true, 2), (60, true, 2), (63, true, 2), (65, true, 2), (68, true, 2), (70, true, 1), (72, true, 2), (73, true, 2), (74, true, 2), (76, true, 2), (90, true, 2), (91, true, 6), (92, false, 12), (93, true, 2), (94, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
