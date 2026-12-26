import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse32

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse32)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 7), (3, true, 36), (4, true, 42), (5, true, 7), (6, true, 35), (7, true, 6), (8, true, 42), (9, true, 42), (10, true, 42), (11, true, 35), (12, true, 35), (13, true, 24), (14, true, 24), (15, true, 24), (16, true, 35), (17, true, 35), (18, true, 35), (19, true, 35), (20, true, 28), (21, true, 7), (22, true, 6), (23, true, 18), (24, true, 24), (25, true, 24), (26, true, 35), (27, true, 35), (28, true, 35), (29, true, 35), (30, true, 24), (31, true, 18), (32, true, 6), (33, true, 18), (34, true, 6), (35, true, 7), (36, true, 14), (37, true, 14), (38, true, 35), (39, true, 35), (40, true, 7), (41, true, 28), (42, true, 18), (43, true, 6), (44, true, 42), (45, true, 35), (46, true, 12), (47, true, 24), (48, true, 30), (49, true, 6), (50, true, 42), (51, true, 12), (52, true, 12), (53, true, 6), (54, true, 35), (55, true, 35), (56, true, 35), (57, true, 35), (58, true, 35), (59, true, 3), (60, true, 14), (61, true, 4), (62, true, 42), (63, true, 42), (64, true, 35), (65, true, 42), (66, true, 42), (67, true, 42), (70, false, 133), (71, true, 42), (72, true, 42), (73, false, 308)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse32_subset r hr

