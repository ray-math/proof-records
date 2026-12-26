import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse44

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse44)
    (cert := [(0, true, 2), (1, true, 8), (2, true, 8), (3, true, 2), (4, true, 62), (5, true, 6), (6, true, 4), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 6), (13, true, 6), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 2), (18, true, 4), (19, true, 6), (20, true, 2), (21, true, 4), (22, true, 2), (23, true, 4), (24, true, 50), (25, true, 10), (26, true, 6), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 52), (32, true, 10), (33, true, 52), (34, true, 10), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 2), (39, true, 4), (40, true, 10), (41, true, 10), (42, true, 52), (43, true, 10), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 52), (49, true, 20), (50, true, 6), (51, true, 20), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 6), (57, true, 4), (58, true, 2), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 1), (63, true, 4), (64, true, 10), (65, true, 10), (66, true, 4), (67, true, 10), (68, true, 10), (69, true, 10), (70, false, 50), (71, true, 10), (74, true, 10), (76, true, 124), (77, true, 52), (78, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse44_subset r hr

