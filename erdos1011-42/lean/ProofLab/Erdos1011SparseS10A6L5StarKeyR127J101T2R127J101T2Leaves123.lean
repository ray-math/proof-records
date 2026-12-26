import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse123

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf123 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse123)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 35), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 10), (12, true, 2), (13, true, 14), (14, true, 14), (15, true, 14), (16, true, 14), (17, true, 42), (18, true, 14), (19, true, 21), (20, true, 35), (21, true, 14), (22, true, 7), (23, true, 7), (24, true, 21), (25, true, 7), (26, true, 12), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 4), (31, true, 6), (32, true, 2), (33, true, 14), (34, true, 14), (35, true, 28), (36, true, 14), (37, true, 21), (38, true, 7), (39, true, 14), (40, true, 12), (41, true, 12), (42, true, 12), (43, true, 8), (44, true, 2), (45, true, 2), (46, true, 5), (47, true, 2), (48, true, 14), (49, true, 14), (50, true, 14), (52, true, 14), (53, true, 28), (54, true, 14), (55, true, 42), (56, true, 14), (57, true, 42), (58, true, 14), (59, false, 21), (60, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse123_subset r hr

