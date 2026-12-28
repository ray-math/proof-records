import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse191

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf382 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse191)
    (cert := [(2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (14, true, 2), (15, true, 2), (16, true, 1), (18, true, 1), (19, true, 1), (20, true, 2), (23, true, 2), (24, true, 2), (27, true, 2), (30, true, 2), (31, true, 2), (35, true, 38), (36, true, 2), (37, true, 48), (38, true, 2), (39, true, 1), (41, true, 10), (42, true, 10), (43, true, 1), (44, true, 1), (46, true, 2), (47, true, 2), (48, true, 9), (50, true, 1), (52, true, 10), (53, true, 10), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 8), (58, true, 4), (60, true, 1), (62, true, 1), (63, true, 1), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 4), (68, true, 1), (69, true, 1), (71, true, 1), (72, true, 2), (73, true, 2), (74, true, 1), (75, true, 1), (76, true, 1), (77, true, 1), (78, true, 2), (79, true, 4), (80, true, 2), (81, true, 4), (82, true, 4), (83, true, 1), (85, true, 40), (86, true, 10), (87, true, 10), (88, true, 10), (89, true, 2), (91, false, 38), (92, true, 48), (94, false, 10), (95, false, 2), (96, false, 2), (97, false, 2), (98, false, 2), (100, false, 4), (101, true, 14), (104, true, 2), (106, true, 20), (107, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse191_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf383 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse191)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 1), (17, true, 1), (19, true, 1), (21, true, 2), (22, true, 2), (25, true, 2), (26, true, 2), (28, true, 2), (29, true, 2), (32, true, 2), (33, true, 10), (34, true, 2), (35, true, 38), (37, true, 40), (38, true, 2), (40, true, 1), (43, true, 1), (44, true, 2), (45, true, 1), (46, true, 2), (47, true, 1), (48, true, 8), (49, true, 1), (51, true, 8), (54, true, 2), (55, true, 2), (56, true, 2), (58, true, 4), (59, true, 1), (61, true, 1), (63, true, 1), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 4), (70, true, 1), (71, true, 2), (72, true, 2), (73, true, 1), (74, true, 2), (76, true, 1), (77, true, 2), (78, true, 2), (79, true, 4), (80, true, 2), (81, true, 4), (82, true, 4), (83, true, 1), (84, true, 2), (85, true, 38), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (91, false, 38), (92, true, 40), (93, true, 12), (94, false, 2), (95, false, 2), (96, false, 2), (97, false, 2), (98, false, 2), (100, false, 4), (101, true, 14), (102, true, 2), (104, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse191_subset r hr


end ProofLab.Erdos1011N41
