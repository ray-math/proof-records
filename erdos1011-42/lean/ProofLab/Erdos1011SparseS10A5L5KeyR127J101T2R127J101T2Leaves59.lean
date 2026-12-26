import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse59

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf59 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse59)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 7), (3, true, 6), (4, true, 14), (5, true, 20), (6, true, 13), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 20), (11, true, 7), (12, true, 6), (13, true, 1), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 7), (18, true, 6), (19, true, 1), (20, true, 7), (21, true, 5), (22, true, 2), (23, true, 20), (24, true, 133), (25, true, 7), (26, true, 20), (27, true, 20), (28, true, 20), (29, true, 7), (30, true, 7), (31, true, 7), (32, true, 7), (33, true, 20), (34, true, 4), (35, true, 16), (36, true, 20), (37, true, 7), (38, true, 7), (39, true, 7), (40, true, 1), (41, true, 6), (42, true, 40), (43, true, 7), (44, true, 4), (45, true, 24), (46, true, 4), (47, true, 16), (48, true, 20), (49, true, 8), (50, true, 24), (51, true, 8), (52, true, 20), (53, true, 7), (54, true, 6), (55, true, 1), (56, true, 7), (57, true, 7), (58, true, 4), (59, true, 3), (60, true, 7), (61, true, 3), (62, true, 13), (63, true, 20), (64, true, 20), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 20), (69, false, 133)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse59_subset r hr

