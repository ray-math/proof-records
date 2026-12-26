import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse45

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse45)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 10), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 10), (13, true, 12), (14, true, 2), (15, true, 8), (16, true, 12), (17, true, 6), (18, true, 4), (19, true, 2), (20, true, 12), (21, true, 8), (22, true, 12), (23, true, 12), (24, true, 12), (25, true, 384), (26, true, 22), (27, true, 22), (28, true, 22), (29, true, 4), (30, true, 18), (31, true, 2), (32, true, 12), (33, true, 8), (34, true, 10), (35, true, 12), (36, true, 6), (37, true, 12), (38, true, 4), (39, true, 12), (40, true, 10), (41, true, 44), (42, true, 44), (43, true, 22), (44, true, 44), (45, true, 22), (46, true, 22), (47, true, 22), (48, true, 22), (49, true, 22), (50, true, 11), (51, true, 12), (52, true, 12), (53, true, 12), (54, true, 12), (55, true, 12), (60, true, 24), (63, true, 12), (64, false, 384)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse45_subset r hr

