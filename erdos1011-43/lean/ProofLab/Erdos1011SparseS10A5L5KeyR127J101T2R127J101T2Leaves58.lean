import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse58

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf58 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse58)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 18), (7, true, 18), (8, true, 11), (9, true, 11), (10, true, 11), (11, true, 18), (12, true, 4), (13, true, 4), (14, true, 6), (15, true, 4), (16, true, 18), (17, true, 6), (18, true, 8), (19, true, 4), (20, true, 158), (21, true, 22), (22, true, 22), (23, true, 22), (24, true, 18), (25, true, 22), (26, true, 11), (27, true, 11), (28, true, 11), (29, true, 11), (30, true, 18), (31, true, 18), (32, true, 18), (33, true, 18), (34, true, 11), (35, true, 11), (36, true, 11), (37, true, 22), (38, true, 18), (39, true, 18), (40, true, 18), (41, true, 14), (42, true, 4), (43, true, 11), (44, true, 22), (45, true, 22), (46, true, 11), (47, true, 18), (48, true, 22), (49, true, 11), (50, true, 11), (51, true, 22), (52, true, 18), (53, true, 10), (54, true, 8), (55, true, 18), (56, true, 18), (57, true, 14), (58, true, 4), (59, true, 7), (60, true, 4), (61, true, 22), (62, true, 22), (63, true, 22), (64, true, 22), (65, true, 22), (66, false, 158), (67, true, 22), (70, true, 22), (73, true, 11), (74, true, 33), (75, true, 22), (77, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse58_subset r hr

