import ProofLab.Erdos1011N41S9A5L5R255J101T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t2_sparse5)
    (cert := [(2, true, 2), (3, true, 4), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 30), (42, true, 4), (43, true, 4), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (54, true, 4), (55, true, 4), (56, true, 2), (57, true, 4), (58, true, 2), (59, true, 4), (60, true, 4), (61, true, 2), (62, true, 4), (63, true, 4), (65, true, 166), (68, true, 34), (70, true, 34), (72, true, 34), (74, true, 34), (76, true, 34), (90, true, 17), (120, true, 4), (123, false, 200)])
    (bcert := [(358, false, 34), (364, false, 30), (366, false, 30), (372, false, 34), (374, false, 22)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t2_sparse5)
    (cert := [(0, true, 460), (1, true, 256), (2, true, 256), (4, true, 156), (6, true, 166), (9, true, 148), (10, true, 412), (11, true, 268), (12, true, 412), (13, true, 376), (15, true, 38), (16, true, 10), (17, true, 38), (18, true, 10), (19, true, 38), (20, true, 10), (21, true, 48), (22, true, 38), (23, true, 38), (24, true, 12), (25, true, 36), (26, true, 48), (27, true, 48), (28, true, 38), (29, true, 38), (30, true, 48), (31, true, 48), (32, true, 48), (33, true, 38), (34, true, 38), (35, true, 48), (36, true, 22), (37, true, 26), (38, true, 48), (39, true, 412), (40, true, 215), (41, true, 412), (42, true, 215), (44, true, 18), (45, true, 215), (46, true, 450), (47, true, 213), (48, true, 221), (49, true, 412), (50, true, 221), (51, true, 412), (52, true, 14), (53, true, 14), (63, true, 412), (64, true, 14), (66, true, 436), (67, true, 18), (69, true, 18), (71, true, 18), (73, true, 18), (75, true, 18), (77, true, 24), (78, true, 14), (79, true, 14), (80, true, 24), (81, true, 24), (82, true, 24), (83, true, 14), (84, true, 14), (85, true, 24), (86, true, 24), (87, true, 24), (88, true, 14), (89, true, 24), (90, true, 9), (91, true, 197), (92, true, 460), (93, true, 460), (94, true, 460), (95, true, 460), (96, true, 460), (97, true, 412), (98, true, 24), (99, true, 14), (100, true, 14), (101, true, 14), (102, true, 24), (103, true, 14), (104, true, 14), (105, true, 24), (106, true, 24), (107, true, 24), (108, true, 14), (109, true, 14), (110, true, 24), (111, true, 24), (112, true, 24), (113, true, 14), (114, true, 24), (115, true, 10), (116, true, 24), (117, true, 14), (118, true, 412), (119, true, 412), (120, true, 1045), (122, true, 866), (123, true, 221)])
    (bcert := [(1380, false, 24), (1381, false, 24), (1382, false, 24), (1384, false, 24), (1385, false, 24), (1388, false, 24), (1390, false, 24), (1396, false, 24), (1398, false, 24), (1412, false, 24), (1413, false, 24), (1414, false, 10), (1416, false, 24), (1417, false, 24), (1444, false, 24), (1445, false, 24), (1446, false, 10), (1448, false, 24), (1449, false, 24), (1476, false, 24), (1477, false, 24), (1478, false, 10), (1480, false, 24), (1481, false, 24), (1508, false, 24), (1510, false, 24), (1516, false, 24), (1518, false, 24), (1524, false, 24), (1526, false, 24)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
