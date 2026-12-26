import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse98

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf98 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse98)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 16), (8, true, 16), (9, true, 21), (10, true, 21), (11, true, 21), (12, true, 4), (13, true, 12), (14, true, 16), (15, true, 12), (16, true, 4), (17, true, 16), (18, true, 42), (19, true, 42), (20, true, 42), (21, true, 42), (22, true, 42), (23, true, 16), (24, true, 42), (25, true, 21), (26, true, 21), (27, true, 21), (28, true, 21), (29, true, 16), (30, true, 6), (31, true, 10), (32, true, 16), (33, true, 14), (34, true, 2), (35, true, 21), (36, true, 21), (37, true, 42), (38, true, 21), (39, true, 42), (40, true, 21), (41, true, 16), (42, true, 16), (43, true, 14), (44, true, 2), (45, true, 10), (46, true, 6), (47, true, 21), (48, true, 21), (49, true, 21), (50, true, 16), (51, true, 42), (52, true, 21), (53, true, 42), (54, true, 21), (55, true, 16), (56, true, 10), (57, true, 6), (58, true, 16), (59, true, 16), (60, true, 16), (61, true, 16), (62, true, 5), (63, true, 42), (64, true, 42), (65, true, 42), (66, true, 42), (67, true, 42), (69, true, 42), (72, true, 21), (74, true, 105), (77, true, 42), (78, true, 42), (79, true, 42), (80, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse98_subset r hr

