import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse54

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse54)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 5), (11, true, 5), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 3), (16, true, 2), (17, true, 5), (18, true, 5), (19, true, 3), (20, true, 2), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 4), (25, true, 85), (26, true, 79), (27, true, 93), (28, true, 87), (29, true, 8), (30, true, 8), (31, true, 5), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 13), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 5), (44, true, 5), (45, true, 5), (46, true, 5), (47, true, 13), (48, true, 8), (49, true, 4), (50, true, 5), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 5), (58, true, 5), (59, true, 13), (60, true, 5), (61, true, 5), (62, true, 13), (63, true, 5), (64, true, 13), (65, true, 13), (66, true, 1), (67, true, 3), (68, true, 87), (69, true, 93), (70, true, 8), (71, true, 8), (72, true, 8), (74, false, 79), (75, true, 180), (76, false, 85), (79, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse54_subset r hr

