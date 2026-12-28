import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse192

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf384 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse192)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 6), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (18, true, 2), (20, true, 2), (21, true, 1), (22, true, 2), (23, true, 1), (25, true, 3), (26, true, 3), (27, true, 2), (28, true, 49), (29, true, 38), (30, true, 4), (31, true, 4), (32, true, 2), (33, true, 2), (35, true, 1), (36, true, 1), (40, true, 1), (43, true, 2), (45, true, 3), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 1), (50, true, 4), (52, true, 2), (53, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 4), (60, true, 2), (62, true, 2), (63, true, 2), (65, true, 4), (68, true, 1), (69, true, 1), (72, true, 4), (73, true, 2), (74, true, 4), (75, true, 2), (76, true, 4), (77, true, 4), (78, true, 1), (80, true, 2), (81, true, 40), (82, true, 3), (83, true, 1), (84, true, 3), (85, true, 2), (86, true, 49), (87, false, 38), (89, true, 6), (90, false, 3), (91, false, 2), (92, false, 2), (93, false, 2), (94, false, 2), (95, false, 2), (96, false, 4), (97, true, 1), (98, true, 2), (99, false, 4), (100, true, 3), (101, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse192_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf385 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse192)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 1), (13, true, 1), (14, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (21, true, 2), (24, true, 2), (25, true, 8), (26, true, 2), (27, true, 2), (28, true, 40), (29, true, 38), (32, true, 2), (33, true, 1), (34, true, 6), (37, true, 1), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 1), (42, true, 5), (44, true, 1), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (50, true, 4), (51, true, 1), (54, true, 1), (55, true, 1), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 4), (61, true, 1), (62, true, 2), (63, true, 2), (64, true, 1), (66, true, 1), (67, true, 1), (70, true, 2), (71, true, 1), (73, true, 2), (74, true, 4), (75, true, 2), (76, true, 4), (77, true, 4), (79, true, 1), (80, true, 2), (81, true, 38), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 40), (87, false, 38), (89, true, 10), (90, false, 2), (91, false, 2), (92, false, 2), (93, false, 2), (94, false, 2), (96, false, 4), (97, true, 12), (98, true, 2), (100, true, 2), (102, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse192_subset r hr


end ProofLab.Erdos1011N41
