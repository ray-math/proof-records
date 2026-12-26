import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse95

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf95 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(1000, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(1000, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse95)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 14), (8, true, 6), (9, true, 8), (10, true, 11), (11, true, 11), (12, true, 11), (13, true, 14), (14, true, 14), (15, true, 14), (16, true, 12), (17, true, 2), (18, true, 140), (19, true, 22), (20, true, 12), (21, true, 2), (22, true, 118), (23, true, 11), (24, true, 11), (25, true, 11), (26, true, 11), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 8), (31, true, 6), (32, true, 11), (33, true, 11), (34, true, 22), (35, true, 11), (36, true, 22), (37, true, 11), (38, true, 4), (39, true, 10), (40, true, 8), (41, true, 6), (42, true, 14), (43, true, 14), (44, true, 22), (45, true, 11), (46, true, 22), (47, true, 22), (48, true, 22), (49, true, 118), (50, true, 14), (51, true, 11), (52, true, 22), (53, true, 22), (54, true, 11), (55, true, 14), (56, true, 14), (57, true, 14), (58, true, 14), (59, true, 14), (60, true, 3), (61, true, 8), (62, true, 22), (63, true, 22), (64, true, 22), (65, true, 22), (66, true, 140), (71, true, 11), (73, true, 55), (76, true, 22), (77, false, 118), (78, true, 184)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse95_subset r hr

