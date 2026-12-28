import ProofLab.Erdos1011N41S9A4L5R253J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse4)
    (cert := [(14, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (75, false, 1), (81, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse4)
    (cert := [(0, true, 32), (1, true, 29), (2, true, 20), (3, true, 20), (4, true, 15), (5, true, 20), (6, true, 26), (7, true, 3), (8, true, 17), (9, true, 29), (10, true, 3), (11, true, 1), (12, true, 2), (13, true, 12), (15, true, 12), (16, true, 23), (17, true, 32), (18, true, 23), (22, true, 12), (23, true, 4), (24, true, 8), (25, true, 3), (26, true, 12), (27, true, 29), (28, true, 133), (29, true, 32), (30, true, 14), (31, true, 23), (32, true, 23), (33, true, 46), (34, true, 3), (35, true, 6), (36, true, 46), (37, true, 3), (38, true, 9), (39, true, 46), (40, true, 14), (41, true, 16), (42, true, 14), (43, true, 5), (44, true, 46), (45, true, 23), (46, true, 23), (47, true, 3), (48, true, 6), (49, true, 1), (50, true, 8), (51, true, 3), (52, true, 23), (53, true, 12), (54, true, 32), (55, true, 29), (56, true, 32), (57, true, 20), (58, true, 18), (59, true, 3), (60, true, 3), (61, true, 6), (62, true, 3), (63, true, 9), (64, true, 3), (65, true, 3), (66, true, 6), (67, true, 9), (68, true, 3), (69, true, 9), (70, true, 9), (71, true, 6), (72, true, 3), (73, true, 3), (74, false, 29), (77, false, 9), (78, false, 133), (80, true, 78)])
    (bcert := [(1126, false, 9), (1134, false, 9), (1142, false, 9), (1158, false, 9), (1166, false, 6), (1174, false, 3), (1190, false, 9), (1198, false, 6), (1222, false, 6), (1230, false, 3), (1254, false, 9), (1262, false, 9), (1270, false, 9), (1286, false, 3), (1302, false, 3), (1380, false, 9), (1381, false, 9), (1384, false, 9), (1385, false, 9), (1388, false, 9), (1389, false, 6), (1396, false, 9), (1412, false, 9), (1413, false, 6), (1416, false, 6), (1417, false, 6), (1420, false, 6), (1421, false, 3), (1428, false, 3), (1444, false, 9), (1445, false, 9), (1448, false, 9), (1449, false, 9), (1452, false, 6), (1453, false, 6), (1476, false, 6), (1477, false, 6), (1480, false, 6), (1484, false, 3), (1508, false, 9), (1516, false, 9), (1524, false, 9), (1540, false, 3), (1556, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
