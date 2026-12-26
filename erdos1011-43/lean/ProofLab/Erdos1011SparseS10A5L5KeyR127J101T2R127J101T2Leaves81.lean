import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse81

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf81 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse81)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 7), (3, true, 20), (4, true, 13), (5, true, 20), (6, true, 20), (7, true, 7), (8, true, 20), (9, true, 13), (10, true, 7), (11, true, 7), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 7), (16, true, 7), (17, true, 4), (18, true, 3), (19, true, 6), (20, true, 1), (21, true, 20), (22, true, 33), (23, true, 20), (24, true, 113), (25, true, 13), (26, true, 33), (27, true, 7), (28, true, 20), (29, true, 20), (30, true, 20), (31, true, 7), (32, true, 7), (33, true, 7), (34, true, 7), (35, true, 20), (36, true, 20), (37, true, 20), (38, true, 7), (39, true, 7), (40, true, 7), (41, true, 1), (42, true, 6), (43, true, 20), (44, true, 20), (45, true, 5), (46, true, 2), (47, true, 40), (48, true, 20), (49, true, 20), (50, true, 20), (51, true, 20), (52, true, 1), (53, true, 6), (54, true, 7), (55, true, 7), (56, true, 4), (57, true, 3), (58, true, 7), (59, true, 7), (60, true, 3), (61, true, 20), (62, true, 13), (63, true, 20), (64, true, 20), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 33), (69, true, 20), (71, true, 13), (73, false, 33), (74, false, 113)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse81_subset r hr

