import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse193

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf386 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse193)
    (cert := [(3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 1), (17, true, 1), (19, true, 1), (20, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (30, true, 2), (31, true, 2), (32, true, 10), (33, true, 10), (34, true, 2), (35, true, 48), (36, true, 38), (39, true, 2), (40, true, 1), (41, true, 10), (42, true, 1), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 1), (47, true, 7), (48, true, 1), (50, true, 10), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 8), (55, true, 4), (56, true, 1), (57, true, 1), (60, true, 1), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 4), (66, true, 1), (67, true, 2), (68, true, 2), (69, true, 1), (70, true, 1), (71, true, 1), (73, true, 2), (74, true, 1), (77, true, 2), (78, true, 4), (79, true, 2), (80, true, 4), (81, true, 4), (82, true, 1), (83, true, 2), (84, true, 38), (85, true, 10), (86, true, 10), (87, true, 10), (88, true, 2), (89, true, 48), (90, false, 38), (92, true, 20), (93, false, 10), (94, false, 2), (95, false, 2), (96, false, 2), (97, false, 2), (99, false, 4), (100, true, 14), (101, true, 2), (103, true, 10), (105, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse193_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf387 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse193)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 3), (6, true, 1), (7, true, 4), (8, true, 4), (10, true, 3), (11, true, 4), (12, true, 4), (14, true, 4), (15, true, 4), (16, true, 2), (17, true, 2), (18, true, 2), (21, true, 4), (22, true, 4), (24, true, 4), (26, true, 4), (28, true, 4), (29, true, 4), (32, true, 4), (33, true, 23), (34, true, 4), (36, true, 76), (37, true, 80), (38, true, 4), (39, true, 4), (40, true, 2), (42, true, 2), (43, true, 5), (44, true, 5), (45, true, 4), (46, true, 3), (47, true, 20), (48, true, 2), (49, true, 19), (51, true, 4), (52, true, 4), (53, true, 4), (55, true, 8), (56, true, 2), (57, true, 1), (58, true, 1), (59, true, 2), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 8), (65, true, 1), (66, true, 5), (68, true, 4), (69, true, 2), (72, true, 4), (74, true, 3), (75, true, 3), (76, true, 1), (77, true, 4), (78, true, 8), (79, true, 4), (80, true, 8), (81, true, 8), (82, true, 2), (83, true, 1), (84, true, 80), (85, true, 4), (86, true, 4), (87, true, 4), (88, true, 4), (90, false, 76), (91, true, 80), (92, true, 27), (93, false, 4), (94, false, 4), (95, false, 4), (96, false, 4), (97, false, 4), (98, false, 1), (99, false, 8), (100, true, 37), (101, true, 4), (102, true, 4), (103, false, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse193_subset r hr


end ProofLab.Erdos1011N41
