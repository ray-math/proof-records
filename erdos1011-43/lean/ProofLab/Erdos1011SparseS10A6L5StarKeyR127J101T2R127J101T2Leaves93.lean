import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse93

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf93 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse93)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 10), (10, true, 6), (11, true, 4), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 6), (16, true, 4), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 8), (24, true, 16), (25, true, 312), (26, true, 16), (27, true, 60), (28, true, 236), (29, true, 10), (30, true, 8), (31, true, 8), (32, true, 8), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 26), (38, true, 8), (39, true, 8), (40, true, 8), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 26), (46, true, 16), (47, true, 16), (48, true, 16), (49, true, 16), (50, true, 8), (51, true, 10), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 16), (57, true, 10), (58, true, 10), (59, true, 26), (60, true, 10), (61, true, 10), (62, true, 26), (63, true, 10), (64, true, 26), (65, true, 26), (66, true, 5), (67, true, 3), (68, true, 16), (69, true, 16), (70, true, 76), (71, true, 252), (73, true, 328), (74, false, 60), (79, true, 16), (81, true, 48), (82, false, 236)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse93_subset r hr

