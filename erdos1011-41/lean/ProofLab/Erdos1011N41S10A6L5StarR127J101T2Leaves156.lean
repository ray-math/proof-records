import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse156

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf312 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse156)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 6), (9, true, 6), (10, true, 7), (12, true, 7), (14, true, 7), (15, true, 6), (17, true, 6), (18, true, 2), (19, true, 4), (20, true, 4), (21, true, 2), (23, true, 10), (24, true, 10), (26, true, 14), (28, true, 108), (29, true, 68), (30, true, 14), (31, true, 6), (32, true, 7), (33, true, 7), (35, true, 7), (37, true, 6), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 20), (43, true, 7), (44, true, 7), (47, true, 7), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 20), (54, true, 14), (55, true, 7), (57, true, 6), (58, true, 7), (59, true, 7), (60, true, 7), (63, true, 7), (64, true, 14), (66, true, 6), (67, true, 6), (68, true, 20), (69, true, 6), (70, true, 6), (71, true, 20), (72, true, 14), (73, true, 14), (74, true, 14), (75, true, 14), (76, true, 14), (77, true, 190), (78, true, 14), (79, true, 14), (80, true, 14), (81, true, 20), (82, true, 20), (85, true, 3), (86, true, 4), (87, true, 14), (88, true, 122), (89, true, 14), (90, true, 82), (91, true, 14), (93, false, 108), (94, false, 68), (95, true, 14), (97, true, 296), (102, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse156_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf313 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse156)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (8, true, 6), (9, true, 6), (11, true, 14), (13, true, 14), (14, true, 14), (15, true, 6), (16, true, 6), (18, true, 6), (20, true, 6), (22, true, 2), (23, true, 8), (24, true, 2), (25, true, 8), (27, true, 56), (28, true, 126), (29, true, 50), (30, true, 14), (31, true, 6), (32, true, 14), (33, true, 14), (34, true, 42), (36, true, 6), (38, true, 6), (40, true, 6), (41, true, 6), (42, true, 20), (43, true, 14), (45, true, 14), (46, true, 14), (48, true, 6), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 20), (56, true, 28), (57, true, 6), (60, true, 14), (61, true, 14), (62, true, 14), (63, true, 28), (65, true, 14), (66, true, 6), (67, true, 6), (68, true, 20), (69, true, 6), (70, true, 6), (71, true, 20), (72, true, 14), (73, true, 14), (74, true, 14), (75, true, 14), (76, true, 14), (77, true, 190), (79, true, 14), (81, true, 20), (82, true, 20), (83, true, 6), (84, true, 1), (88, true, 140), (89, true, 14), (90, true, 64), (91, true, 14), (93, false, 126), (94, false, 50), (95, true, 14), (97, true, 268), (98, true, 56), (99, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse156_subset r hr


end ProofLab.Erdos1011N41
