import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse287

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf574 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse287)
    (cert := [(0, true, 45), (1, true, 40), (2, true, 25), (3, true, 10), (8, true, 15), (9, true, 30), (11, true, 40), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (28, true, 5), (30, true, 24), (31, true, 23), (32, true, 1), (33, true, 24), (35, true, 5), (37, true, 5), (39, true, 5), (43, true, 20), (44, true, 20), (46, true, 5), (47, true, 5), (48, true, 45), (49, true, 5), (50, true, 40), (52, true, 235), (53, true, 45), (55, true, 5), (58, true, 5), (59, true, 40), (60, true, 8), (61, true, 16), (62, true, 22), (63, true, 2), (68, true, 5), (70, true, 5), (72, true, 5), (75, true, 40), (76, true, 5), (78, true, 24), (80, true, 24), (81, true, 24), (83, true, 5), (85, true, 5), (87, true, 5), (90, true, 40), (91, true, 5), (92, true, 32), (93, true, 8), (94, true, 24), (97, true, 45), (98, true, 19), (99, true, 8), (101, true, 40), (102, true, 16), (103, true, 8), (106, true, 8), (107, true, 5), (110, true, 40), (111, true, 5), (114, true, 40), (115, true, 5), (116, true, 45), (117, true, 45), (118, true, 45), (119, true, 45), (120, true, 45), (121, true, 280), (122, true, 20), (123, true, 45), (124, true, 45), (125, true, 40), (127, true, 40), (129, true, 4), (130, true, 16), (131, true, 15), (132, true, 30), (133, true, 40), (134, true, 275), (135, true, 45), (136, true, 40), (137, true, 5), (139, true, 40), (140, false, 235), (141, true, 45), (142, false, 24), (144, true, 45), (145, true, 615), (146, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse287_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf575 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse287)
    (cert := [(0, true, 14), (1, true, 9), (2, true, 4), (4, true, 9), (5, true, 5), (6, true, 80), (7, true, 89), (9, true, 14), (10, true, 10), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 14), (22, true, 4), (27, true, 4), (29, true, 14), (31, true, 14), (34, true, 14), (36, true, 4), (38, true, 4), (40, true, 4), (41, true, 4), (42, true, 2), (44, true, 10), (45, true, 6), (50, true, 14), (51, true, 267), (52, true, 201), (53, true, 14), (54, true, 89), (56, true, 52), (57, true, 4), (60, true, 14), (62, true, 14), (64, true, 75), (65, true, 14), (66, true, 14), (67, true, 75), (69, true, 4), (71, true, 4), (73, true, 4), (74, true, 4), (75, true, 18), (77, true, 14), (79, true, 14), (82, true, 14), (84, true, 4), (86, true, 4), (88, true, 4), (89, true, 4), (90, true, 18), (92, true, 28), (95, true, 4), (96, true, 28), (100, true, 14), (102, true, 14), (104, true, 14), (105, true, 14), (108, true, 4), (109, true, 4), (110, true, 18), (112, true, 4), (113, true, 4), (114, true, 18), (118, true, 4), (126, true, 18), (127, true, 18), (128, true, 4), (129, true, 3), (131, true, 10), (132, true, 14), (133, true, 14), (134, true, 215), (135, true, 66), (136, true, 14), (139, true, 281), (140, false, 201), (141, true, 103), (142, true, 89), (143, false, 75), (146, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse287_subset r hr


end ProofLab.Erdos1011N41
