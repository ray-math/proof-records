import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse313

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf626 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse313)
    (cert := [(0, true, 12), (2, true, 4), (4, true, 12), (5, true, 12), (7, true, 6), (8, true, 12), (9, true, 12), (10, true, 12), (12, true, 12), (14, true, 12), (15, true, 12), (16, true, 2), (17, true, 2), (18, true, 12), (21, true, 12), (22, true, 12), (23, true, 2), (25, true, 2), (27, true, 2), (28, true, 2), (29, true, 6), (30, true, 8), (31, true, 114), (32, true, 12), (33, true, 126), (34, true, 12), (35, true, 12), (37, true, 2), (38, true, 12), (39, true, 29), (42, true, 12), (44, true, 12), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 14), (50, true, 12), (52, true, 12), (53, true, 12), (54, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (59, true, 14), (60, true, 17), (63, true, 8), (64, true, 16), (65, true, 2), (67, true, 12), (68, true, 12), (69, true, 11), (70, true, 1), (72, true, 12), (74, true, 12), (76, true, 12), (77, true, 2), (78, true, 2), (79, true, 14), (80, true, 2), (81, true, 2), (83, true, 2), (84, true, 12), (85, true, 2), (86, true, 14), (87, true, 14), (88, true, 1), (90, true, 5), (91, true, 12), (92, true, 12), (93, true, 126), (94, true, 12), (95, true, 12), (98, true, 12), (99, true, 138), (100, false, 114), (101, true, 17), (106, true, 12), (107, true, 12), (108, false, 41)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse313_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf627 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse313)
    (cert := [(1, true, 6), (3, true, 6), (5, true, 6), (6, true, 6), (10, true, 6), (11, true, 5), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 1), (17, true, 1), (19, true, 6), (20, true, 6), (22, true, 6), (24, true, 1), (25, true, 1), (26, true, 1), (28, true, 1), (29, true, 3), (30, true, 4), (31, true, 51), (32, true, 6), (33, true, 57), (34, true, 6), (36, true, 29), (37, true, 1), (38, true, 6), (40, true, 6), (41, true, 23), (43, true, 6), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 7), (50, true, 6), (51, true, 6), (53, true, 6), (54, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 7), (60, true, 11), (61, true, 6), (62, true, 6), (63, true, 6), (66, true, 1), (67, true, 12), (71, true, 6), (73, true, 12), (75, true, 6), (77, true, 1), (78, true, 1), (79, true, 7), (80, true, 1), (82, true, 1), (83, true, 4), (84, true, 3), (85, true, 1), (86, true, 7), (87, true, 7), (89, true, 1), (90, true, 2), (92, true, 6), (93, true, 57), (95, true, 6), (96, true, 6), (98, true, 6), (99, true, 63), (100, false, 51), (101, true, 17), (106, true, 29), (107, true, 6), (109, false, 29)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse313_subset r hr


end ProofLab.Erdos1011N41
