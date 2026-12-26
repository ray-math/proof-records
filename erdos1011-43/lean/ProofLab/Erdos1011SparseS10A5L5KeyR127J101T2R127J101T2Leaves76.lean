import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse76

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse76)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 8), (4, true, 30), (5, true, 30), (6, true, 22), (7, true, 30), (8, true, 20), (9, true, 30), (10, true, 30), (11, true, 20), (12, true, 8), (13, true, 2), (14, true, 6), (15, true, 50), (16, true, 30), (17, true, 20), (18, true, 30), (19, true, 10), (20, true, 10), (21, true, 6), (22, true, 2), (23, true, 8), (24, true, 8), (25, true, 8), (26, true, 30), (27, true, 316), (28, true, 30), (29, true, 8), (30, true, 286), (31, true, 50), (32, true, 50), (33, true, 8), (34, true, 8), (35, true, 6), (36, true, 2), (37, true, 8), (38, true, 30), (39, true, 20), (40, true, 10), (41, true, 30), (42, true, 10), (43, true, 20), (44, true, 30), (45, true, 8), (46, true, 8), (47, true, 8), (48, true, 4), (49, true, 4), (50, true, 100), (51, true, 8), (52, true, 100), (53, true, 50), (54, true, 100), (55, true, 30), (56, true, 4), (57, true, 16), (58, true, 8), (59, true, 8), (60, true, 8), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 17), (65, true, 30), (66, true, 30), (67, true, 30), (68, true, 22), (69, true, 30), (70, true, 30), (71, true, 30), (72, true, 316), (73, true, 30), (74, false, 336)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse76_subset r hr

