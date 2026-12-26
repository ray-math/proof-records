import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse69

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse69)
    (cert := [(0, true, 7), (1, true, 3), (2, true, 3), (3, true, 7), (4, true, 67), (5, true, 6), (6, true, 4), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 67), (11, true, 10), (12, true, 10), (13, true, 4), (14, true, 2), (15, true, 6), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 10), (24, true, 117), (25, true, 10), (26, true, 6), (27, true, 10), (28, true, 67), (29, true, 10), (30, true, 10), (31, true, 6), (32, true, 6), (33, true, 4), (34, true, 2), (35, true, 6), (36, true, 10), (37, true, 10), (38, true, 57), (39, true, 10), (40, true, 6), (41, true, 6), (42, true, 4), (43, true, 2), (44, true, 6), (45, true, 10), (46, true, 57), (47, true, 20), (48, true, 6), (49, true, 20), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 10), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 4), (59, true, 2), (60, true, 1), (61, true, 4), (62, true, 10), (63, true, 10), (64, true, 4), (65, true, 10), (66, true, 10), (67, true, 10), (68, true, 10), (70, false, 117), (72, true, 67), (74, true, 10), (75, true, 67), (76, false, 57)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse69_subset r hr

