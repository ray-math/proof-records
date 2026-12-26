import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse89

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf89 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse89)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 4), (9, true, 6), (10, true, 10), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 4), (15, true, 6), (16, true, 6), (17, true, 4), (18, true, 10), (19, true, 10), (20, true, 12), (21, true, 8), (22, true, 6), (23, true, 16), (24, true, 312), (25, true, 204), (26, true, 16), (27, true, 92), (28, true, 10), (29, true, 8), (30, true, 8), (31, true, 16), (32, true, 8), (33, true, 16), (34, true, 8), (35, true, 8), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 26), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (48, true, 26), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 10), (53, true, 16), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 8), (58, true, 10), (59, true, 10), (60, true, 26), (61, true, 10), (62, true, 10), (63, true, 26), (64, true, 10), (65, true, 26), (66, true, 26), (67, true, 5), (68, true, 3), (69, true, 16), (70, true, 16), (71, true, 220), (72, true, 108), (73, true, 16), (75, true, 328), (76, false, 204), (77, true, 16), (79, true, 48), (82, false, 92)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse89_subset r hr

