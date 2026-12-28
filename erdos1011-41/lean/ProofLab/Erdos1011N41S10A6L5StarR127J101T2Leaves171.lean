import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse171

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf342 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1064, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1064, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse171)
    (cert := [(0, true, 14), (2, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 6), (11, true, 6), (12, true, 14), (14, true, 14), (15, true, 14), (17, true, 6), (19, true, 6), (20, true, 4), (21, true, 2), (23, true, 6), (24, true, 10), (25, true, 8), (26, true, 2), (27, true, 82), (28, true, 94), (29, true, 42), (30, true, 6), (31, true, 14), (32, true, 14), (34, true, 28), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 6), (41, true, 20), (42, true, 14), (43, true, 14), (45, true, 14), (46, true, 6), (47, true, 6), (49, true, 6), (50, true, 6), (52, true, 20), (53, true, 28), (55, true, 6), (57, true, 14), (59, true, 14), (60, true, 14), (62, true, 28), (65, true, 6), (66, true, 6), (67, true, 20), (68, true, 6), (69, true, 14), (70, true, 14), (71, true, 96), (72, true, 14), (73, true, 14), (74, true, 108), (75, true, 20), (76, true, 6), (77, true, 20), (78, true, 20), (79, true, 6), (80, true, 1), (81, true, 108), (82, true, 96), (84, true, 14), (87, false, 94), (89, false, 82), (90, false, 14), (91, true, 42), (92, true, 254), (93, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse171_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf343 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1064, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1064, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse171)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (6, true, 14), (8, true, 14), (9, true, 14), (10, true, 6), (11, true, 6), (12, true, 14), (13, true, 14), (16, true, 14), (18, true, 6), (19, true, 6), (20, true, 2), (21, true, 4), (22, true, 4), (23, true, 2), (24, true, 12), (25, true, 8), (27, true, 30), (28, true, 146), (29, true, 42), (30, true, 6), (31, true, 14), (33, true, 14), (35, true, 14), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 20), (42, true, 14), (43, true, 14), (44, true, 28), (46, true, 6), (47, true, 6), (48, true, 6), (50, true, 6), (51, true, 20), (54, true, 28), (55, true, 6), (56, true, 14), (58, true, 14), (61, true, 14), (63, true, 28), (64, true, 6), (66, true, 6), (67, true, 20), (68, true, 6), (69, true, 14), (70, true, 14), (71, true, 44), (72, true, 14), (73, true, 14), (74, true, 160), (75, true, 20), (76, true, 6), (77, true, 20), (78, true, 20), (79, true, 6), (80, true, 1), (81, true, 146), (82, true, 44), (83, true, 14), (84, true, 14), (85, true, 14), (87, false, 146), (89, false, 30), (90, false, 14), (91, true, 42), (92, true, 254), (94, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse171_subset r hr


end ProofLab.Erdos1011N41
