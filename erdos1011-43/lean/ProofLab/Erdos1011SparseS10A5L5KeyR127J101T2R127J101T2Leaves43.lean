import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse43

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse43)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 6), (3, true, 16), (4, true, 22), (5, true, 16), (6, true, 6), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 22), (11, true, 14), (12, true, 14), (13, true, 22), (14, true, 22), (15, true, 22), (16, true, 4), (17, true, 10), (18, true, 14), (19, true, 4), (20, true, 8), (21, true, 2), (22, true, 14), (23, true, 140), (24, true, 22), (25, true, 22), (26, true, 14), (27, true, 143), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 22), (32, true, 22), (33, true, 14), (34, true, 14), (35, true, 14), (36, true, 14), (37, true, 22), (38, true, 22), (39, true, 22), (40, true, 14), (41, true, 14), (42, true, 14), (43, true, 14), (44, true, 121), (45, true, 44), (46, true, 14), (47, true, 44), (48, true, 22), (49, true, 33), (50, true, 11), (51, true, 22), (52, true, 14), (53, true, 8), (54, true, 6), (55, true, 14), (56, true, 12), (57, true, 2), (58, true, 8), (59, true, 6), (60, true, 3), (61, true, 8), (62, true, 16), (63, true, 6), (64, true, 22), (65, true, 22), (66, true, 22), (67, true, 22), (68, false, 140), (69, true, 22), (71, true, 22), (72, true, 143), (74, true, 44), (75, false, 121)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse43_subset r hr

