import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse10

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse10)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 36), (3, true, 42), (4, true, 42), (5, true, 6), (6, true, 42), (7, true, 42), (8, true, 42), (9, true, 21), (10, true, 14), (11, true, 35), (12, true, 24), (13, true, 12), (14, true, 12), (15, true, 24), (16, true, 35), (17, true, 35), (18, true, 35), (19, true, 35), (20, true, 7), (21, true, 28), (22, true, 24), (23, true, 24), (24, true, 24), (25, true, 28), (26, true, 7), (27, true, 35), (28, true, 21), (29, true, 14), (30, true, 35), (31, true, 24), (32, true, 18), (33, true, 6), (34, true, 18), (35, true, 6), (36, true, 7), (37, true, 28), (38, true, 35), (39, true, 35), (40, true, 35), (41, true, 18), (42, true, 18), (43, true, 30), (44, true, 35), (45, true, 30), (46, true, 12), (47, true, 24), (48, true, 6), (49, true, 42), (50, true, 12), (51, true, 12), (52, true, 6), (53, true, 35), (54, true, 35), (55, true, 35), (56, true, 35), (57, true, 35), (58, true, 3), (59, true, 14), (60, true, 4), (61, true, 42), (62, true, 42), (63, true, 42), (64, true, 42), (65, true, 42), (66, false, 280), (68, true, 42), (69, false, 161), (71, true, 42), (72, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse10_subset r hr

