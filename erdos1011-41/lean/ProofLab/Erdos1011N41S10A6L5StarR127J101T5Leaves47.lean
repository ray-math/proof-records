import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse47

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf94 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse47)
    (cert := [(0, true, 408), (2, true, 48), (3, true, 48), (4, true, 48), (5, true, 48), (7, true, 48), (9, true, 48), (10, true, 48), (12, true, 44), (14, true, 48), (17, true, 8), (19, true, 8), (22, true, 27), (24, true, 27), (25, true, 27), (27, true, 8), (29, true, 8), (30, true, 8), (32, true, 8), (34, true, 40), (35, true, 16), (40, true, 408), (41, true, 408), (42, true, 360), (47, true, 48), (48, true, 48), (49, true, 48), (50, true, 8), (52, true, 27), (54, true, 27), (56, true, 27), (58, true, 8), (60, true, 8), (62, true, 8), (64, true, 8), (66, true, 56), (69, true, 27), (70, true, 21), (72, true, 6), (73, true, 12), (74, true, 15), (75, true, 8), (77, true, 8), (79, true, 8), (81, true, 8), (83, true, 56), (85, true, 21), (86, true, 48), (87, true, 6), (89, true, 8), (90, true, 15), (92, true, 3), (93, true, 42), (94, true, 15), (95, true, 6), (97, true, 21), (98, true, 36), (99, true, 18), (102, true, 6), (104, true, 8), (105, true, 8), (107, true, 56), (109, true, 8), (111, true, 8), (113, true, 56), (115, true, 4), (116, true, 4), (118, true, 56), (120, true, 32), (121, true, 24), (123, true, 3), (124, true, 4), (126, true, 17), (127, true, 408), (128, true, 48), (129, true, 360), (130, true, 48), (131, true, 48), (132, true, 816), (134, false, 360), (136, true, 144)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse47_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf95 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse47)
    (cert := [(0, true, 182), (1, true, 182), (3, true, 182), (4, true, 26), (6, true, 156), (8, true, 182), (9, true, 182), (10, true, 182), (11, true, 182), (13, true, 182), (15, true, 182), (16, true, 182), (18, true, 56), (20, true, 56), (21, true, 104), (23, true, 104), (26, true, 104), (27, true, 14), (28, true, 42), (29, true, 56), (31, true, 56), (33, true, 56), (36, true, 70), (37, true, 28), (38, true, 14), (39, true, 126), (43, true, 182), (44, true, 182), (45, true, 182), (46, true, 2296), (51, true, 56), (53, true, 104), (54, true, 26), (55, true, 78), (56, true, 78), (57, true, 26), (59, true, 56), (61, true, 56), (63, true, 56), (65, true, 56), (67, true, 238), (68, true, 26), (69, true, 78), (71, true, 104), (74, true, 104), (76, true, 56), (78, true, 56), (80, true, 56), (82, true, 56), (84, true, 238), (85, true, 78), (86, true, 156), (87, true, 52), (88, true, 56), (90, true, 52), (91, true, 182), (94, true, 52), (96, true, 26), (97, true, 182), (98, true, 78), (100, true, 26), (101, true, 26), (103, true, 56), (105, true, 56), (106, true, 182), (108, true, 56), (110, true, 56), (112, true, 56), (114, true, 238), (117, true, 56), (119, true, 238), (122, true, 238), (123, true, 13), (125, true, 56), (126, true, 22), (128, true, 182), (129, true, 182), (130, true, 182), (131, true, 182), (134, true, 546), (135, false, 2296)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse47_subset r hr


end ProofLab.Erdos1011N41
