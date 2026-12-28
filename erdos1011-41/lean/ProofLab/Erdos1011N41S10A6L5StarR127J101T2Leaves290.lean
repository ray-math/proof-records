import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse290

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf580 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse290)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 11), (4, true, 2), (5, true, 1), (6, true, 11), (7, true, 2), (9, true, 2), (10, true, 1), (12, true, 2), (13, true, 2), (14, true, 2), (30, true, 2), (33, true, 2), (35, true, 2), (49, true, 2), (51, true, 2), (52, true, 11), (53, true, 2), (54, true, 2), (55, true, 21), (56, true, 19), (64, true, 2), (65, true, 11), (66, true, 2), (69, true, 2), (71, true, 9), (76, true, 2), (86, true, 2), (87, true, 2), (89, true, 2), (90, true, 2), (101, true, 2), (103, true, 4), (108, true, 4), (112, true, 2), (115, true, 2), (116, true, 2), (117, true, 2), (121, true, 2), (125, true, 2), (127, true, 2), (129, true, 2), (130, true, 1), (133, true, 2), (134, true, 2), (135, true, 2), (136, true, 19), (137, true, 2), (139, true, 23), (140, false, 19), (143, false, 9), (144, true, 15), (145, true, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse290_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf581 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse290)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (8, true, 22), (9, true, 22), (11, true, 22), (15, true, 22), (16, true, 16), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 28), (23, true, 2), (24, true, 4), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 10), (29, true, 18), (31, true, 11), (32, true, 6), (34, true, 11), (36, true, 11), (37, true, 6), (38, true, 6), (39, true, 28), (40, true, 6), (41, true, 6), (42, true, 28), (43, true, 6), (44, true, 28), (45, true, 4), (46, true, 2), (47, true, 22), (48, true, 50), (50, true, 6), (54, true, 238), (55, true, 804), (56, true, 568), (57, true, 6), (58, true, 22), (59, true, 214), (60, true, 6), (61, true, 6), (62, true, 28), (63, true, 216), (67, true, 11), (68, true, 6), (70, true, 11), (72, true, 22), (73, true, 11), (74, true, 22), (75, true, 227), (76, true, 11), (77, true, 6), (78, true, 6), (79, true, 28), (80, true, 6), (81, true, 6), (82, true, 28), (83, true, 6), (84, true, 28), (85, true, 28), (86, true, 50), (87, true, 11), (88, true, 6), (89, true, 11), (91, true, 11), (92, true, 6), (93, true, 6), (94, true, 28), (95, true, 6), (96, true, 6), (97, true, 28), (98, true, 6), (99, true, 28), (100, true, 28), (101, true, 50), (102, true, 6), (104, true, 11), (105, true, 22), (106, true, 6), (107, true, 28), (109, true, 11), (110, true, 11), (111, true, 11), (113, true, 22), (114, true, 11), (118, true, 6), (119, true, 28), (120, true, 28), (121, true, 50), (122, true, 6), (123, true, 28), (124, true, 28), (125, true, 50), (126, true, 28), (128, true, 50), (129, true, 50), (131, true, 6), (132, true, 5), (133, true, 22), (134, true, 16), (136, true, 590), (137, true, 236), (139, true, 1042), (140, false, 568), (141, true, 22), (143, true, 282), (146, false, 214), (147, false, 216)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse290_subset r hr


end ProofLab.Erdos1011N41
