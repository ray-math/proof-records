import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse58

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf58 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse58)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 5), (4, true, 2), (5, true, 5), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 45), (23, true, 2), (24, true, 47), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 3), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 4), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 4), (41, true, 1), (42, true, 2), (43, true, 1), (44, true, 2), (45, true, 3), (46, true, 1), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 4), (52, true, 2), (53, true, 4), (54, true, 4), (55, true, 1), (56, true, 47), (57, true, 2), (58, true, 2), (60, false, 45), (61, true, 49), (62, true, 2), (63, false, 2), (64, false, 2), (65, false, 2), (66, false, 2), (67, false, 2), (68, false, 2), (69, false, 4), (70, false, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse58_subset r hr

