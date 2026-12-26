import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse42

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse42)
    (cert := [(0, true, 10), (1, true, 8), (2, true, 8), (3, true, 62), (4, true, 2), (5, true, 54), (6, true, 6), (7, true, 4), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 6), (14, true, 6), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 6), (19, true, 6), (20, true, 4), (21, true, 2), (22, true, 4), (23, true, 2), (24, true, 112), (25, true, 10), (26, true, 62), (27, true, 6), (28, true, 62), (29, true, 10), (30, true, 10), (31, true, 52), (32, true, 10), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 2), (37, true, 4), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 20), (46, true, 6), (47, true, 20), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 6), (53, true, 4), (54, true, 2), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 1), (59, true, 4), (60, true, 10), (61, true, 10), (62, true, 4), (63, true, 10), (64, true, 10), (65, true, 10), (66, false, 112), (67, true, 10), (68, true, 62), (70, true, 62), (72, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse42_subset r hr

