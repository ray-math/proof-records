import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse66

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse66)
    (cert := [(0, true, 2), (1, true, 8), (2, true, 8), (3, true, 2), (4, true, 62), (5, true, 6), (6, true, 4), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 62), (11, true, 10), (12, true, 10), (13, true, 4), (14, true, 2), (15, true, 6), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 10), (24, true, 112), (25, true, 6), (26, true, 10), (27, true, 62), (28, true, 10), (29, true, 10), (30, true, 6), (31, true, 6), (32, true, 4), (33, true, 2), (34, true, 6), (35, true, 10), (36, true, 10), (37, true, 52), (38, true, 10), (39, true, 6), (40, true, 6), (41, true, 4), (42, true, 2), (43, true, 6), (44, true, 10), (45, true, 52), (46, true, 20), (47, true, 6), (48, true, 20), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 4), (58, true, 2), (59, true, 1), (60, true, 4), (61, true, 10), (62, true, 10), (63, true, 4), (64, true, 10), (65, true, 10), (66, true, 10), (67, true, 10), (69, false, 112), (71, true, 62), (74, true, 62), (75, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse66_subset r hr

