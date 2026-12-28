import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse176

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf352 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse176)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 22), (11, true, 16), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 28), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 4), (23, true, 2), (24, true, 16), (25, true, 12), (27, true, 11), (29, true, 6), (31, true, 11), (32, true, 11), (33, true, 6), (34, true, 6), (35, true, 28), (37, true, 6), (38, true, 6), (40, true, 28), (41, true, 6), (42, true, 4), (43, true, 22), (44, true, 2), (45, true, 28), (48, true, 50), (51, true, 376), (52, true, 6), (53, true, 406), (54, true, 614), (55, true, 428), (56, true, 6), (59, true, 6), (60, true, 6), (61, true, 28), (63, true, 11), (64, true, 216), (67, true, 6), (69, true, 11), (70, true, 11), (71, true, 6), (72, true, 6), (73, true, 28), (75, true, 6), (76, true, 6), (77, true, 28), (78, true, 6), (79, true, 28), (81, true, 28), (82, true, 50), (83, true, 11), (84, true, 6), (85, true, 11), (86, true, 11), (88, true, 6), (89, true, 6), (90, true, 28), (92, true, 6), (93, true, 6), (94, true, 28), (95, true, 6), (96, true, 28), (98, true, 28), (99, true, 50), (101, true, 6), (102, true, 11), (103, true, 22), (105, true, 6), (106, true, 28), (107, true, 22), (108, true, 11), (110, true, 11), (111, true, 22), (113, true, 22), (114, true, 11), (116, true, 22), (118, true, 227), (119, true, 22), (120, true, 6), (121, true, 28), (122, true, 28), (123, true, 50), (124, true, 6), (125, true, 28), (126, true, 28), (128, true, 50), (129, true, 28), (130, true, 50), (132, true, 50), (135, true, 6), (136, true, 5), (137, true, 400), (138, true, 398), (139, true, 22), (140, true, 22), (141, true, 22), (143, false, 406), (144, true, 1042), (145, false, 376), (146, true, 304), (148, false, 216)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse176_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf353 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse176)
    (cert := [(0, true, 8), (2, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (18, true, 3), (26, true, 3), (28, true, 8), (30, true, 8), (32, true, 8), (36, true, 3), (39, true, 3), (43, true, 2), (44, true, 1), (46, true, 3), (47, true, 5), (49, true, 5), (50, true, 1), (51, true, 93), (53, true, 15), (57, true, 40), (58, true, 23), (61, true, 3), (62, true, 8), (65, true, 8), (66, true, 101), (68, true, 32), (70, true, 8), (74, true, 3), (77, true, 3), (80, true, 3), (81, true, 3), (82, true, 11), (83, true, 8), (85, true, 8), (87, true, 8), (91, true, 3), (94, true, 3), (97, true, 3), (98, true, 3), (100, true, 11), (104, true, 16), (106, true, 3), (107, true, 16), (109, true, 8), (112, true, 16), (113, true, 8), (115, true, 8), (116, true, 8), (117, true, 8), (121, true, 3), (122, true, 3), (123, true, 11), (125, true, 3), (127, true, 3), (128, true, 11), (129, true, 3), (131, true, 11), (132, true, 11), (133, true, 3), (134, true, 1), (137, true, 23), (138, true, 101), (140, true, 8), (141, true, 8), (143, false, 15), (145, false, 93), (146, true, 24), (147, true, 63), (148, true, 109), (149, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse176_subset r hr


end ProofLab.Erdos1011N41
