import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse2)
    (cert := [(0, true, 52), (1, true, 8), (2, true, 16), (3, true, 4), (7, true, 32), (8, true, 32), (13, true, 40), (15, true, 40), (16, true, 40), (18, true, 12), (19, true, 12), (20, true, 35), (21, true, 12), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 35), (26, true, 35), (27, true, 5), (28, true, 30), (29, true, 30), (30, true, 5), (31, true, 202), (32, true, 20), (33, true, 20), (34, true, 20), (35, true, 52), (36, true, 20), (37, true, 76), (38, true, 35), (39, true, 35), (40, true, 35), (41, true, 35), (43, true, 20), (44, true, 40), (45, true, 35), (46, true, 32), (47, true, 28), (49, true, 40), (50, true, 56), (54, true, 40), (55, true, 12), (56, true, 35), (57, true, 12), (58, true, 10), (59, true, 25), (60, true, 12), (61, true, 35), (62, true, 12), (63, true, 5), (64, true, 10), (65, true, 20), (66, true, 12), (67, true, 15), (68, true, 20), (69, true, 15), (70, true, 5), (72, true, 1), (73, true, 48), (74, true, 52), (75, true, 52), (76, true, 52), (77, true, 40), (78, true, 24), (79, true, 12), (80, true, 12), (81, true, 12), (82, true, 12), (83, true, 12), (84, true, 12), (85, true, 12), (86, true, 12), (87, false, 202), (88, true, 148), (89, false, 116)])
    (bcert := [(1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1257, false, 12), (1260, false, 12), (1261, false, 12), (1262, false, 12), (1268, false, 12), (1270, false, 12), (1284, false, 12), (1285, false, 12), (1288, false, 12), (1289, false, 12), (1292, false, 12), (1293, false, 12), (1316, false, 12), (1317, false, 12), (1320, false, 12), (1321, false, 12), (1324, false, 12), (1325, false, 12), (1348, false, 12), (1349, false, 12), (1352, false, 12), (1356, false, 12), (1380, false, 12), (1381, false, 12), (1382, false, 12), (1384, false, 12), (1385, false, 12), (1388, false, 12), (1389, false, 12), (1390, false, 12), (1396, false, 12), (1398, false, 12), (1412, false, 12), (1413, false, 12), (1416, false, 12), (1417, false, 12), (1420, false, 12), (1421, false, 12), (1444, false, 12), (1445, false, 12), (1448, false, 12), (1449, false, 12), (1452, false, 12), (1453, false, 12), (1476, false, 12), (1477, false, 12), (1480, false, 12), (1484, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse2)
    (cert := [(0, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (15, true, 2), (16, true, 2), (17, true, 2), (22, true, 1), (23, true, 1), (24, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 2), (36, true, 9), (37, true, 1), (42, true, 11), (46, true, 1), (47, true, 2), (48, true, 2), (51, true, 1), (52, true, 11), (53, true, 2), (71, true, 1), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (88, true, 12), (89, true, 9), (90, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
