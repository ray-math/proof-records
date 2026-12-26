import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 6), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 62), (14, true, 4), (15, true, 4), (16, true, 2), (17, true, 4), (18, true, 4), (19, true, 2), (20, true, 4), (21, true, 4), (22, true, 2), (23, true, 4), (24, true, 2), (25, true, 4), (26, true, 120), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 64), (36, true, 14), (37, true, 6), (38, true, 20), (39, true, 10), (40, true, 4), (41, true, 16), (42, true, 4), (43, true, 6), (44, true, 2), (45, true, 4), (46, true, 4), (47, true, 10), (48, true, 10), (49, true, 10), (50, true, 5), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 4), (56, false, 120), (57, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse0_subset r hr

