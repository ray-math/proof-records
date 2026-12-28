import ProofLab.Erdos1011N41S9A4L5R253J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 3 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 3 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t3_sparse1)
    (cert := [(0, true, 514), (2, true, 39), (3, true, 105), (4, true, 234), (6, true, 369), (7, true, 105), (8, true, 336), (9, true, 336), (10, true, 33), (11, true, 33), (13, true, 112), (14, true, 168), (15, true, 168), (16, true, 33), (17, true, 33), (18, true, 33), (19, true, 33), (20, true, 33), (21, true, 33), (22, true, 336), (23, true, 33), (24, true, 33), (25, true, 33), (26, true, 168), (27, true, 33), (28, true, 66), (29, true, 33), (30, true, 6), (31, true, 27), (32, true, 33), (33, true, 33), (34, true, 33), (35, true, 15), (36, true, 51), (37, true, 66), (38, true, 66), (39, true, 33), (40, true, 33), (41, true, 33), (42, true, 33), (43, true, 33), (44, true, 66), (45, true, 66), (46, true, 66), (47, true, 33), (48, true, 33), (49, true, 60), (50, true, 6), (51, true, 448), (52, true, 168), (53, true, 270), (54, true, 234), (55, true, 312), (56, true, 201), (57, true, 165), (58, true, 138), (59, true, 112), (60, true, 224), (61, true, 33), (62, true, 33), (63, true, 33), (64, true, 336), (65, true, 33), (66, true, 33), (67, true, 33), (68, true, 336), (69, true, 198), (70, true, 138), (71, true, 224), (72, true, 112), (73, true, 168), (74, true, 195), (76, true, 309), (77, true, 33), (78, true, 330), (79, true, 6), (80, true, 81), (84, true, 336), (85, true, 33), (86, true, 33), (87, true, 33), (88, true, 33), (89, true, 33), (90, true, 33), (91, true, 33), (92, true, 168), (94, true, 514), (95, true, 178), (96, true, 547), (97, true, 547), (98, true, 547), (99, true, 231), (100, true, 33), (101, true, 33), (102, true, 33), (103, true, 33), (104, true, 33), (105, true, 33), (106, true, 33), (107, true, 33), (108, true, 33), (109, true, 66), (110, true, 33), (111, true, 33), (112, true, 66), (113, true, 33), (114, true, 33), (115, true, 33), (116, true, 33), (117, true, 33), (118, true, 33), (119, true, 33), (120, true, 33), (121, true, 33), (122, true, 33), (123, true, 33), (124, true, 33), (125, true, 33), (126, true, 33), (127, true, 33), (128, true, 33), (129, true, 33), (130, true, 33), (131, true, 33), (132, true, 144), (133, true, 448), (135, false, 81)])
    (bcert := [(1380, false, 33), (1381, false, 33), (1384, false, 33), (1388, false, 33), (1396, false, 33), (1412, false, 33), (1416, false, 33), (1444, false, 33), (1448, false, 33), (1476, false, 33), (1480, false, 33), (1508, false, 33), (1516, false, 33), (1524, false, 33)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 3 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 3 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t3_sparse1)
    (cert := [(0, true, 8), (1, true, 2), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 4), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (12, true, 6), (13, true, 2), (22, true, 6), (51, true, 8), (54, true, 6), (56, true, 6), (59, true, 2), (60, true, 4), (64, true, 6), (68, true, 6), (69, true, 2), (70, true, 4), (71, true, 4), (72, true, 2), (75, true, 6), (81, true, 6), (82, true, 6), (83, true, 6), (93, true, 3), (94, true, 8), (96, true, 4), (97, true, 8), (98, true, 2), (133, true, 8), (135, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
