import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse83

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf83 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse83)
    (cert := [(0, true, 34), (1, true, 32), (2, true, 32), (3, true, 30), (4, true, 34), (5, true, 68), (6, true, 2), (7, true, 2), (8, true, 34), (9, true, 34), (10, true, 34), (11, true, 34), (12, true, 34), (13, true, 6), (14, true, 26), (15, true, 6), (16, true, 22), (17, true, 4), (18, true, 4), (19, true, 34), (20, true, 34), (21, true, 34), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 34), (27, true, 34), (28, true, 34), (29, true, 68), (30, true, 34), (31, true, 4), (32, true, 68), (33, true, 268), (34, true, 34), (35, true, 34), (36, true, 34), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 34), (42, true, 34), (43, true, 34), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 200), (49, true, 68), (50, true, 4), (51, true, 68), (52, true, 34), (53, true, 52), (54, true, 16), (55, true, 34), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 4), (61, true, 4), (62, true, 13), (63, true, 2), (64, true, 2), (65, true, 34), (66, true, 34), (67, true, 34), (68, true, 34), (69, true, 34), (71, true, 34), (72, true, 302), (74, false, 34), (75, true, 136), (76, false, 200)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse83_subset r hr

