import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse102

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf102 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse102)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 8), (10, true, 8), (11, true, 13), (12, true, 13), (13, true, 13), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 4), (19, true, 2), (20, true, 2), (21, true, 26), (22, true, 276), (23, true, 26), (24, true, 302), (25, true, 52), (26, true, 26), (27, true, 8), (28, true, 13), (29, true, 13), (30, true, 39), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 34), (36, true, 13), (37, true, 13), (38, true, 13), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 34), (44, true, 26), (45, true, 26), (46, true, 26), (47, true, 13), (48, true, 26), (49, true, 8), (50, true, 26), (51, true, 13), (52, true, 13), (53, true, 13), (54, true, 13), (55, true, 8), (56, true, 8), (57, true, 34), (58, true, 8), (59, true, 8), (60, true, 6), (61, true, 18), (62, true, 10), (63, true, 8), (64, true, 34), (65, true, 34), (66, true, 8), (67, true, 5), (68, true, 26), (69, true, 302), (70, true, 26), (71, true, 26), (72, true, 26), (74, true, 26), (75, true, 354), (76, false, 276), (77, true, 78), (78, true, 26), (79, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse102_subset r hr

