import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse243

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf486 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse243)
    (cert := [(0, true, 21), (1, true, 21), (2, true, 21), (4, true, 21), (5, true, 119), (7, true, 119), (8, true, 21), (9, true, 266), (10, true, 189), (11, true, 21), (12, true, 21), (13, true, 21), (15, true, 21), (17, true, 6), (18, true, 6), (19, true, 42), (21, true, 42), (25, true, 21), (26, true, 21), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 6), (32, true, 21), (33, true, 3), (34, true, 3), (35, true, 21), (38, true, 168), (39, true, 168), (41, true, 21), (43, true, 664), (44, true, 357), (45, true, 685), (46, true, 6), (47, true, 42), (50, true, 42), (53, true, 98), (54, true, 42), (57, true, 6), (58, true, 6), (59, true, 6), (62, true, 48), (64, true, 21), (65, true, 21), (66, true, 21), (67, true, 21), (69, true, 42), (71, true, 6), (72, true, 6), (73, true, 6), (74, true, 48), (76, true, 35), (77, true, 21), (78, true, 28), (80, true, 6), (81, true, 84), (83, true, 35), (84, true, 7), (86, true, 84), (88, true, 21), (89, true, 21), (91, true, 6), (92, true, 48), (94, true, 6), (95, true, 48), (97, true, 48), (99, true, 3), (100, true, 18), (102, true, 21), (103, true, 685), (104, true, 21), (107, true, 21), (108, false, 664), (110, true, 1042), (111, false, 6), (112, false, 6), (113, false, 6), (114, false, 6), (115, false, 6), (116, false, 48), (117, false, 98), (118, false, 168), (119, false, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse243_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf487 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse243)
    (cert := [(2, true, 1), (3, true, 1), (5, true, 1), (6, true, 1), (8, true, 1), (10, true, 1), (11, true, 1), (12, true, 3), (14, true, 10), (16, true, 1), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 2), (33, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (40, true, 1), (41, true, 1), (42, true, 2), (43, true, 1), (44, true, 10), (48, true, 1), (49, true, 3), (51, true, 1), (52, true, 3), (55, true, 4), (56, true, 9), (60, true, 1), (61, true, 1), (62, true, 2), (63, true, 69), (65, true, 4), (68, true, 4), (70, true, 4), (75, true, 4), (79, true, 8), (82, true, 8), (85, true, 4), (87, true, 8), (88, true, 1), (90, true, 3), (93, true, 4), (96, true, 4), (98, true, 4), (100, true, 2), (101, true, 1), (103, true, 2), (104, true, 1), (105, true, 1), (107, true, 3), (108, false, 1), (110, true, 10), (116, false, 4), (119, true, 1), (121, false, 9), (122, false, 69)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse243_subset r hr


end ProofLab.Erdos1011N41
