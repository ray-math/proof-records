import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse114

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf228 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse114)
    (cert := [(0, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 56), (9, true, 6), (10, true, 6), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (19, true, 2), (20, true, 8), (21, true, 2), (22, true, 8), (23, true, 14), (24, true, 126), (25, true, 50), (26, true, 42), (27, true, 42), (29, true, 6), (31, true, 14), (32, true, 14), (35, true, 14), (36, true, 6), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 20), (42, true, 14), (43, true, 14), (44, true, 14), (45, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 20), (52, true, 14), (53, true, 14), (54, true, 6), (57, true, 28), (59, true, 14), (62, true, 28), (64, true, 14), (65, true, 6), (66, true, 6), (67, true, 20), (69, true, 6), (70, true, 6), (71, true, 20), (72, true, 14), (73, true, 14), (74, true, 14), (75, true, 14), (76, true, 14), (77, true, 274), (78, true, 14), (80, true, 20), (81, true, 20), (82, true, 6), (83, true, 1), (84, true, 14), (85, true, 140), (86, true, 14), (87, true, 50), (88, true, 14), (91, false, 126), (92, false, 50), (93, false, 42), (95, true, 352), (96, true, 14), (97, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse114_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf229 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse114)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 6), (10, true, 6), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 6), (15, true, 6), (16, true, 6), (18, true, 6), (19, true, 2), (20, true, 8), (21, true, 8), (22, true, 2), (23, true, 14), (24, true, 82), (25, true, 94), (28, true, 56), (30, true, 6), (31, true, 14), (33, true, 14), (34, true, 42), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 20), (42, true, 14), (43, true, 14), (44, true, 14), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 20), (51, true, 14), (53, true, 14), (55, true, 6), (56, true, 14), (58, true, 14), (60, true, 14), (61, true, 28), (63, true, 14), (65, true, 6), (66, true, 6), (68, true, 20), (69, true, 6), (70, true, 6), (71, true, 20), (72, true, 14), (73, true, 14), (74, true, 14), (75, true, 14), (76, true, 14), (77, true, 190), (79, true, 14), (80, true, 20), (81, true, 20), (82, true, 6), (83, true, 1), (84, true, 14), (85, true, 82), (86, true, 14), (87, true, 108), (88, true, 14), (89, true, 14), (91, false, 82), (92, false, 94), (95, true, 268), (96, true, 14), (97, true, 56), (98, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse114_subset r hr


end ProofLab.Erdos1011N41
