import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse183

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf366 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse183)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (4, true, 10), (6, true, 4), (8, true, 6), (9, true, 6), (11, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (19, true, 6), (20, true, 6), (22, true, 6), (23, true, 6), (25, true, 6), (28, true, 6), (29, true, 6), (31, true, 6), (33, true, 6), (34, true, 6), (36, true, 30), (37, true, 6), (38, true, 124), (39, true, 130), (40, true, 6), (41, true, 10), (42, true, 6), (43, true, 4), (44, true, 2), (45, true, 24), (50, true, 6), (51, true, 4), (53, true, 6), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 12), (59, true, 6), (61, true, 6), (62, true, 6), (64, true, 6), (65, true, 6), (66, true, 6), (67, true, 12), (69, true, 6), (70, true, 6), (71, true, 6), (72, true, 10), (73, true, 2), (75, true, 6), (78, true, 12), (79, true, 6), (80, true, 12), (81, true, 6), (82, true, 12), (83, true, 12), (84, true, 3), (86, true, 130), (87, true, 6), (88, true, 6), (89, true, 6), (90, true, 6), (92, false, 124), (93, true, 130), (94, true, 36), (95, false, 6), (96, false, 6), (97, false, 6), (98, false, 6), (99, false, 6), (100, false, 6), (101, false, 12), (102, false, 4), (104, false, 24), (105, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse183_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf367 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse183)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 8), (5, true, 2), (6, true, 8), (7, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (21, true, 2), (24, true, 2), (26, true, 2), (27, true, 2), (30, true, 2), (32, true, 2), (35, true, 4), (37, true, 16), (38, true, 48), (39, true, 50), (42, true, 2), (43, true, 2), (46, true, 2), (47, true, 2), (48, true, 22), (49, true, 2), (51, true, 6), (52, true, 2), (54, true, 14), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 4), (59, true, 2), (60, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 4), (68, true, 4), (71, true, 2), (72, true, 4), (74, true, 2), (76, true, 2), (77, true, 2), (79, true, 2), (80, true, 4), (81, true, 2), (82, true, 4), (83, true, 4), (84, true, 1), (85, true, 2), (86, true, 48), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (92, false, 48), (93, true, 50), (94, true, 16), (95, false, 2), (96, false, 2), (97, false, 2), (98, false, 2), (99, false, 2), (100, false, 2), (101, false, 4), (102, false, 6), (104, true, 26), (105, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse183_subset r hr


end ProofLab.Erdos1011N41
