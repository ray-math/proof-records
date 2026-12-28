import ProofLab.Erdos1011N41S9A4L5R253J101T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse9)
    (cert := [(0, true, 154), (1, true, 11), (2, true, 30), (3, true, 19), (4, true, 16), (5, true, 46), (6, true, 46), (7, true, 46), (8, true, 92), (9, true, 23), (10, true, 23), (11, true, 46), (12, true, 23), (13, true, 16), (14, true, 16), (15, true, 8), (16, true, 16), (17, true, 16), (18, true, 6), (19, true, 2), (20, true, 6), (21, true, 10), (22, true, 14), (23, true, 2), (24, true, 138), (25, true, 92), (26, true, 23), (27, true, 20), (28, true, 18), (29, true, 31), (30, true, 23), (31, true, 31), (32, true, 7), (33, true, 31), (34, true, 138), (35, true, 46), (36, true, 8), (37, true, 8), (38, true, 46), (39, true, 8), (40, true, 8), (41, true, 46), (42, true, 22), (43, true, 24), (44, true, 46), (45, true, 23), (46, true, 1), (47, true, 37), (48, true, 31), (49, true, 46), (50, true, 46), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 23), (57, true, 154), (58, true, 108), (59, true, 154), (60, true, 154), (61, true, 154), (62, true, 27), (63, true, 16), (64, true, 8), (65, true, 8), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 8), (72, true, 8), (73, true, 8), (74, true, 8), (75, true, 8), (76, true, 8), (77, true, 8), (78, true, 8), (79, true, 138), (80, true, 92), (81, true, 138)])
    (bcert := [(1126, false, 8), (1134, false, 8), (1142, false, 8), (1158, false, 8), (1190, false, 8), (1222, false, 8), (1254, false, 8), (1262, false, 8), (1270, false, 8), (1380, false, 8), (1381, false, 8), (1384, false, 8), (1385, false, 8), (1388, false, 8), (1396, false, 8), (1412, false, 8), (1413, false, 8), (1416, false, 8), (1417, false, 8), (1444, false, 8), (1445, false, 8), (1448, false, 8), (1449, false, 8), (1476, false, 8), (1477, false, 8), (1480, false, 8), (1508, false, 8), (1516, false, 8), (1524, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
