import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse49

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse49)
    (cert := [(0, true, 10), (1, true, 3), (2, true, 6), (3, true, 3), (4, true, 7), (5, true, 64), (6, true, 10), (7, true, 4), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 6), (13, true, 6), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 6), (18, true, 6), (19, true, 4), (20, true, 2), (21, true, 4), (22, true, 2), (23, true, 50), (24, true, 10), (25, true, 67), (26, true, 10), (27, true, 67), (28, true, 6), (29, true, 67), (30, true, 10), (31, true, 10), (32, true, 57), (33, true, 10), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 4), (45, true, 2), (46, true, 20), (47, true, 6), (48, true, 20), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 4), (58, true, 2), (59, true, 1), (60, true, 4), (61, true, 10), (62, true, 4), (63, true, 10), (64, true, 10), (65, true, 10), (66, true, 10), (67, false, 50), (68, true, 10), (69, true, 67), (71, true, 67), (72, true, 77), (74, false, 57)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse49_subset r hr

