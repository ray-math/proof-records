import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse7)
    (cert := [(0, true, 190), (1, true, 1596), (2, true, 114), (3, true, 57), (4, true, 114), (5, true, 114), (6, true, 114), (8, true, 76), (9, true, 76), (10, true, 3), (11, true, 38), (12, true, 38), (13, true, 57), (14, true, 57), (16, true, 57), (17, true, 3), (19, true, 3), (21, true, 3), (22, true, 3), (29, true, 114), (30, true, 57), (31, true, 57), (33, true, 76), (34, true, 1482), (35, true, 57), (36, true, 190), (37, true, 1463), (38, true, 95), (39, true, 3), (40, true, 76), (41, true, 76), (43, true, 76), (44, true, 3), (45, true, 76), (47, true, 76), (49, true, 76), (50, true, 3), (51, true, 3), (52, true, 9), (53, true, 108), (54, true, 76), (56, true, 76), (58, true, 76), (59, true, 190), (60, true, 133), (61, true, 38), (62, true, 3), (63, true, 171), (64, true, 38), (65, true, 38), (66, true, 133), (67, true, 38), (69, true, 114), (70, true, 3), (71, true, 3), (72, true, 105), (73, true, 12), (76, true, 76), (77, true, 76), (79, true, 76), (80, true, 3), (81, true, 3), (82, true, 42), (83, true, 75), (85, true, 76), (87, true, 76), (89, true, 76), (90, true, 3), (91, true, 81), (92, true, 36), (93, true, 102), (94, true, 15), (97, true, 76), (98, true, 3), (99, true, 54), (100, true, 190), (101, true, 190), (102, true, 190), (103, true, 190), (104, true, 187), (105, true, 114), (107, true, 76), (108, true, 76), (109, true, 76), (110, true, 76), (111, true, 76), (112, true, 76), (113, true, 76), (114, true, 76), (115, true, 76), (116, true, 76), (117, true, 76), (118, true, 76), (119, true, 76), (120, true, 76), (121, true, 76), (122, true, 76), (123, true, 76), (124, true, 76), (125, true, 76), (126, true, 76), (127, true, 76), (129, true, 190), (130, false, 114), (131, false, 1482), (132, true, 114), (134, true, 1748), (135, false, 117)])
    (bcert := [(1252, false, 76), (1253, false, 76), (1254, false, 76), (1256, false, 76), (1257, false, 76), (1260, false, 76), (1262, false, 76), (1268, false, 76), (1270, false, 76), (1272, false, 76), (1284, false, 76), (1285, false, 76), (1286, false, 76), (1288, false, 76), (1289, false, 76), (1300, false, 76), (1302, false, 76), (1304, false, 76), (1316, false, 76), (1317, false, 76), (1318, false, 76), (1320, false, 76), (1321, false, 76), (1332, false, 76), (1334, false, 76), (1336, false, 76), (1348, false, 76), (1349, false, 76), (1350, false, 76), (1352, false, 76), (1353, false, 76), (1364, false, 76), (1366, false, 76), (1368, false, 76)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse7)
    (cert := [(0, true, 59), (1, true, 126), (2, true, 22), (4, true, 55), (5, true, 22), (6, true, 22), (7, true, 33), (8, true, 4), (9, true, 4), (12, true, 4), (13, true, 11), (14, true, 11), (15, true, 4), (16, true, 11), (18, true, 4), (20, true, 4), (23, true, 59), (24, true, 59), (25, true, 59), (26, true, 59), (27, true, 2), (28, true, 2), (29, true, 55), (30, true, 11), (31, true, 11), (32, true, 4), (34, true, 104), (35, true, 11), (36, true, 26), (37, true, 75), (40, true, 4), (41, true, 4), (42, true, 4), (45, true, 4), (46, true, 4), (48, true, 4), (53, true, 22), (54, true, 4), (55, true, 4), (57, true, 4), (59, true, 48), (60, true, 11), (61, true, 22), (63, true, 37), (64, true, 4), (66, true, 11), (67, true, 15), (68, true, 7), (69, true, 22), (74, true, 22), (75, true, 4), (77, true, 4), (78, true, 4), (84, true, 22), (85, true, 4), (86, true, 2), (87, true, 2), (88, true, 4), (91, true, 22), (94, true, 11), (95, true, 11), (96, true, 3), (97, true, 1), (99, true, 11), (100, true, 59), (101, true, 59), (102, true, 59), (103, true, 59), (104, true, 59), (105, true, 22), (106, true, 4), (129, true, 48), (130, false, 26), (131, false, 104), (132, true, 55), (134, true, 101), (135, true, 214)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
