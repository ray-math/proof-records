import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse184

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf368 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse184)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 8), (4, true, 2), (5, true, 8), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (22, true, 2), (25, true, 2), (26, true, 2), (29, true, 2), (31, true, 2), (33, true, 2), (35, true, 4), (37, true, 14), (41, true, 48), (42, true, 62), (43, true, 2), (44, true, 2), (47, true, 14), (48, true, 14), (49, true, 20), (51, true, 2), (52, true, 6), (53, true, 2), (55, true, 14), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 12), (60, true, 4), (61, true, 2), (64, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 4), (71, true, 4), (73, true, 2), (74, true, 4), (76, true, 2), (79, true, 2), (80, true, 2), (82, true, 2), (83, true, 4), (84, true, 2), (85, true, 4), (86, true, 4), (87, true, 1), (89, true, 50), (90, true, 14), (91, true, 14), (92, true, 14), (93, true, 2), (95, false, 48), (96, true, 62), (97, true, 14), (98, false, 14), (99, false, 2), (100, false, 2), (101, false, 2), (102, false, 2), (103, false, 2), (104, false, 4), (105, false, 6), (107, true, 48), (108, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse184_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf369 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse184)
    (cert := [(2, true, 10), (3, true, 6), (5, true, 10), (6, true, 6), (7, true, 6), (9, true, 6), (12, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (19, true, 6), (21, true, 6), (23, true, 6), (24, true, 6), (27, true, 6), (28, true, 6), (30, true, 6), (32, true, 6), (34, true, 12), (36, true, 30), (37, true, 6), (38, true, 6), (39, true, 10), (40, true, 130), (41, true, 124), (43, true, 6), (45, true, 6), (46, true, 24), (50, true, 6), (52, true, 4), (54, true, 6), (56, true, 6), (57, true, 6), (58, true, 6), (60, true, 12), (62, true, 6), (63, true, 6), (65, true, 6), (67, true, 6), (68, true, 6), (69, true, 6), (70, true, 12), (71, true, 10), (72, true, 2), (73, true, 6), (74, true, 4), (75, true, 8), (77, true, 6), (78, true, 6), (81, true, 6), (82, true, 6), (83, true, 12), (84, true, 6), (85, true, 12), (86, true, 12), (87, true, 3), (88, true, 6), (89, true, 130), (90, true, 6), (92, true, 6), (93, true, 6), (94, true, 130), (95, false, 124), (97, true, 36), (98, false, 6), (99, false, 6), (100, false, 6), (101, false, 6), (102, false, 6), (103, false, 6), (104, false, 12), (105, false, 4), (106, true, 16), (109, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse184_subset r hr


end ProofLab.Erdos1011N41
