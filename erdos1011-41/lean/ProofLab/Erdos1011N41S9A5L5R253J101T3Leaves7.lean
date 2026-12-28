import ProofLab.Erdos1011N41S9A5L5R253J101T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t3_sparse7)
    (cert := [(0, true, 1), (2, true, 1), (4, true, 1), (5, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (18, true, 1), (19, true, 1), (42, true, 9), (45, true, 1), (46, true, 1), (48, true, 1), (50, true, 1), (51, true, 2), (52, true, 1), (53, true, 1), (56, true, 2), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 2), (64, true, 4), (70, true, 1), (71, true, 1), (88, true, 1), (90, true, 1), (93, true, 1), (135, true, 2), (137, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t3_sparse7)
    (cert := [(0, true, 250), (1, true, 148), (2, true, 148), (3, true, 78), (5, true, 229), (6, true, 75), (7, true, 226), (8, true, 154), (9, true, 226), (10, true, 208), (12, true, 9), (13, true, 9), (14, true, 12), (15, true, 12), (16, true, 12), (17, true, 12), (20, true, 12), (21, true, 12), (22, true, 9), (23, true, 24), (24, true, 12), (25, true, 12), (26, true, 18), (27, true, 6), (28, true, 24), (29, true, 24), (30, true, 12), (31, true, 12), (32, true, 24), (33, true, 17), (34, true, 7), (35, true, 24), (36, true, 12), (37, true, 12), (38, true, 24), (39, true, 24), (40, true, 24), (41, true, 226), (43, true, 226), (44, true, 9), (45, true, 6), (46, true, 229), (47, true, 9), (48, true, 229), (49, true, 244), (50, true, 229), (52, true, 226), (53, true, 226), (54, true, 12), (55, true, 12), (57, true, 12), (58, true, 12), (65, true, 226), (66, true, 10), (67, true, 2), (68, true, 12), (69, true, 9), (70, true, 6), (71, true, 229), (72, true, 18), (73, true, 18), (74, true, 12), (75, true, 12), (76, true, 12), (77, true, 12), (78, true, 24), (79, true, 12), (80, true, 12), (81, true, 12), (82, true, 12), (83, true, 24), (84, true, 12), (85, true, 12), (86, true, 12), (87, true, 9), (89, true, 104), (90, true, 250), (91, true, 250), (92, true, 250), (93, true, 250), (94, true, 250), (95, true, 78), (96, true, 12), (97, true, 12), (98, true, 12), (99, true, 12), (100, true, 12), (101, true, 12), (102, true, 12), (103, true, 12), (104, true, 12), (105, true, 24), (106, true, 12), (107, true, 12), (108, true, 24), (109, true, 12), (110, true, 12), (111, true, 24), (112, true, 12), (113, true, 12), (114, true, 12), (115, true, 12), (116, true, 12), (117, true, 12), (118, true, 12), (119, true, 12), (120, true, 12), (121, true, 12), (122, true, 24), (123, true, 12), (124, true, 12), (125, true, 12), (126, true, 12), (127, true, 24), (128, true, 12), (129, true, 12), (130, true, 12), (131, true, 12), (132, true, 12), (133, true, 12), (134, true, 467), (135, true, 452), (136, true, 226), (137, true, 226)])
    (bcert := [(1380, false, 12), (1381, false, 12), (1384, false, 12), (1385, false, 12), (1388, false, 12), (1396, false, 12), (1412, false, 12), (1413, false, 12), (1416, false, 12), (1417, false, 12), (1444, false, 12), (1445, false, 12), (1448, false, 12), (1449, false, 12), (1476, false, 12), (1477, false, 12), (1480, false, 12), (1481, false, 12), (1508, false, 12), (1516, false, 12), (1524, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
