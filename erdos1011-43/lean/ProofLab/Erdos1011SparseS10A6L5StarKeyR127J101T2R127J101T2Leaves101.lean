import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse101

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf101 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse101)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 8), (10, true, 8), (11, true, 26), (12, true, 26), (13, true, 26), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 4), (19, true, 2), (20, true, 2), (21, true, 26), (22, true, 276), (23, true, 26), (24, true, 302), (25, true, 26), (26, true, 8), (27, true, 26), (28, true, 26), (29, true, 52), (30, true, 8), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 34), (35, true, 26), (36, true, 26), (37, true, 26), (38, true, 78), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 34), (44, true, 26), (45, true, 26), (46, true, 8), (47, true, 26), (48, true, 26), (49, true, 26), (50, true, 52), (51, true, 26), (52, true, 8), (53, true, 8), (54, true, 34), (55, true, 8), (56, true, 8), (57, true, 6), (58, true, 18), (59, true, 10), (60, true, 8), (61, true, 34), (62, true, 34), (63, true, 4), (64, true, 9), (65, true, 302), (66, true, 26), (67, true, 26), (68, true, 26), (70, true, 26), (71, true, 328), (72, false, 276), (74, false, 78), (75, true, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse101_subset r hr

