import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse11)
    (cert := [(0, true, 61), (1, true, 40), (2, true, 80), (3, true, 56), (4, true, 59), (5, true, 56), (6, true, 40), (7, true, 40), (9, true, 8), (10, true, 40), (11, true, 40), (12, true, 30), (13, true, 40), (14, true, 24), (15, true, 24), (16, true, 24), (17, true, 2), (18, true, 30), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 20), (24, true, 10), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 30), (29, true, 10), (30, true, 20), (31, true, 2), (32, true, 40), (33, true, 24), (34, true, 372), (36, true, 24), (37, true, 267), (38, true, 2), (39, true, 30), (41, true, 21), (42, true, 21), (43, true, 21), (45, true, 30), (47, true, 21), (48, true, 21), (49, true, 21), (51, true, 30), (52, true, 30), (55, true, 21), (56, true, 8), (58, true, 64), (60, true, 49), (61, true, 56), (62, true, 16), (63, true, 48), (65, true, 72), (66, true, 48), (67, true, 21), (69, true, 20), (71, true, 10), (73, true, 49), (74, true, 40), (75, true, 20), (76, true, 10), (78, true, 49), (79, true, 40), (81, true, 30), (82, true, 6), (83, true, 18), (85, true, 80), (86, true, 80), (87, true, 61), (88, true, 61), (89, true, 50), (90, true, 2), (91, true, 57), (93, true, 19), (94, true, 19), (95, true, 19), (96, true, 19), (97, true, 19), (98, true, 19), (99, true, 19), (100, true, 19), (101, true, 19), (102, true, 19), (103, true, 38), (104, true, 19), (105, true, 38), (106, true, 19), (107, true, 38), (108, true, 19), (109, true, 19), (110, true, 40), (112, false, 291), (113, false, 372)])
    (bcert := [(1252, false, 38), (1253, false, 38), (1254, false, 38), (1256, false, 38), (1257, false, 19), (1260, false, 38), (1261, false, 38), (1262, false, 38), (1268, false, 38), (1270, false, 38), (1272, false, 19), (1284, false, 38), (1285, false, 38), (1286, false, 38), (1288, false, 19), (1289, false, 19), (1292, false, 38), (1293, false, 38), (1294, false, 38), (1316, false, 38), (1317, false, 38), (1318, false, 38), (1320, false, 19), (1321, false, 19), (1324, false, 38), (1325, false, 38), (1326, false, 38), (1348, false, 38), (1349, false, 38), (1350, false, 38), (1352, false, 19), (1356, false, 38), (1380, false, 19), (1381, false, 19), (1382, false, 19), (1384, false, 19), (1388, false, 19), (1389, false, 19), (1390, false, 19), (1396, false, 19), (1398, false, 19), (1412, false, 19), (1413, false, 19), (1414, false, 19), (1420, false, 19), (1421, false, 19), (1422, false, 19), (1444, false, 19), (1445, false, 19), (1446, false, 19), (1452, false, 19), (1453, false, 19), (1454, false, 19), (1476, false, 19), (1477, false, 19), (1478, false, 19), (1484, false, 19)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse11)
    (cert := [(0, true, 1232), (1, true, 616), (2, true, 1232), (4, true, 616), (6, true, 616), (7, true, 616), (8, true, 784), (9, true, 280), (10, true, 616), (11, true, 616), (12, true, 264), (13, true, 616), (14, true, 448), (15, true, 448), (16, true, 448), (17, true, 21), (18, true, 88), (19, true, 176), (20, true, 21), (21, true, 21), (22, true, 21), (23, true, 264), (25, true, 21), (26, true, 21), (27, true, 21), (28, true, 264), (30, true, 264), (31, true, 21), (32, true, 616), (33, true, 448), (35, true, 616), (36, true, 448), (37, true, 9184), (38, true, 616), (40, true, 264), (41, true, 616), (42, true, 616), (44, true, 616), (46, true, 264), (47, true, 616), (48, true, 616), (50, true, 616), (51, true, 264), (53, true, 88), (54, true, 176), (55, true, 616), (57, true, 672), (58, true, 672), (59, true, 264), (61, true, 784), (62, true, 560), (63, true, 784), (64, true, 112), (65, true, 1344), (66, true, 896), (68, true, 616), (69, true, 88), (70, true, 176), (72, true, 264), (74, true, 616), (75, true, 264), (77, true, 264), (79, true, 616), (80, true, 88), (81, true, 176), (83, true, 264), (84, true, 184), (85, true, 1232), (86, true, 1232), (87, true, 1232), (88, true, 1232), (89, true, 968), (90, true, 21), (91, true, 595), (92, true, 595), (93, true, 595), (94, true, 595), (95, true, 595), (96, true, 595), (97, true, 595), (98, true, 595), (99, true, 595), (101, true, 595), (103, true, 595), (105, true, 595), (107, true, 595), (108, true, 595), (110, true, 616), (112, false, 9632), (113, true, 616)])
    (bcert := [(1252, false, 595), (1253, false, 595), (1254, false, 595), (1256, false, 595), (1257, false, 595), (1260, false, 595), (1261, false, 595), (1262, false, 595), (1268, false, 595), (1270, false, 595), (1284, false, 595), (1285, false, 595), (1286, false, 595), (1288, false, 595), (1289, false, 595), (1292, false, 595), (1293, false, 595), (1294, false, 595), (1316, false, 595), (1317, false, 595), (1318, false, 595), (1320, false, 595), (1321, false, 595), (1324, false, 595), (1325, false, 595), (1326, false, 595), (1348, false, 595), (1349, false, 595), (1350, false, 595), (1352, false, 595), (1356, false, 595)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
