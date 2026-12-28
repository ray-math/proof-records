import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse18)
    (cert := [(20, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (102, false, 1), (103, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse18)
    (cert := [(0, true, 448), (1, true, 448), (2, true, 336), (3, true, 56), (4, true, 56), (5, true, 112), (6, true, 56), (7, true, 168), (8, true, 56), (9, true, 96), (10, true, 56), (11, true, 56), (12, true, 112), (13, true, 56), (14, true, 112), (15, true, 35), (16, true, 35), (17, true, 35), (18, true, 96), (19, true, 56), (21, true, 336), (22, true, 357), (23, true, 280), (27, true, 96), (28, true, 280), (29, true, 357), (30, true, 280), (31, true, 56), (32, true, 96), (33, true, 96), (34, true, 56), (35, true, 280), (36, true, 35), (37, true, 35), (38, true, 35), (39, true, 336), (40, true, 413), (41, true, 96), (42, true, 56), (43, true, 96), (44, true, 56), (45, true, 96), (46, true, 72), (47, true, 24), (48, true, 56), (49, true, 315), (50, true, 96), (51, true, 315), (52, true, 56), (53, true, 28), (54, true, 42), (55, true, 357), (56, true, 504), (57, true, 70), (58, true, 96), (59, true, 80), (60, true, 16), (61, true, 56), (62, true, 88), (63, true, 8), (64, true, 8), (65, true, 88), (66, true, 56), (67, true, 56), (68, true, 96), (69, true, 35), (70, true, 96), (71, true, 9), (72, true, 352), (73, true, 504), (74, true, 448), (75, true, 448), (76, true, 448), (77, true, 280), (78, true, 168), (79, true, 56), (80, true, 56), (81, true, 56), (82, true, 56), (83, true, 56), (84, true, 56), (85, true, 56), (86, true, 56), (87, true, 56), (88, true, 56), (89, true, 56), (90, true, 56), (91, true, 28), (92, true, 56), (93, true, 28), (94, true, 56), (95, true, 28), (96, true, 28), (97, true, 280), (98, true, 749), (100, true, 546), (101, true, 917), (102, true, 973)])
    (bcert := [(1252, false, 112), (1253, false, 112), (1254, false, 112), (1256, false, 112), (1257, false, 56), (1260, false, 112), (1262, false, 112), (1268, false, 112), (1270, false, 112), (1272, false, 56), (1284, false, 112), (1285, false, 56), (1286, false, 56), (1288, false, 56), (1289, false, 28), (1300, false, 56), (1304, false, 28), (1316, false, 112), (1317, false, 112), (1318, false, 56), (1320, false, 56), (1321, false, 56), (1348, false, 56), (1349, false, 56), (1352, false, 28), (1380, false, 112), (1381, false, 112), (1382, false, 112), (1384, false, 112), (1385, false, 56), (1388, false, 112), (1390, false, 112), (1396, false, 112), (1398, false, 112), (1400, false, 56), (1412, false, 112), (1413, false, 56), (1414, false, 56), (1416, false, 56), (1417, false, 28), (1428, false, 56), (1432, false, 28), (1444, false, 112), (1445, false, 112), (1446, false, 56), (1448, false, 56), (1449, false, 56), (1476, false, 56), (1477, false, 56), (1480, false, 28), (1508, false, 56), (1509, false, 56), (1510, false, 56), (1512, false, 56), (1516, false, 56), (1518, false, 56), (1524, false, 56), (1526, false, 56), (1540, false, 56), (1572, false, 56), (1573, false, 56)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
