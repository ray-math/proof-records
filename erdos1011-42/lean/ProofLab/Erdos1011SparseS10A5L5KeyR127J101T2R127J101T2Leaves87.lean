import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse87

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf87 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse87)
    (cert := [(0, true, 20), (1, true, 13), (2, true, 6), (3, true, 13), (4, true, 7), (5, true, 114), (6, true, 20), (7, true, 14), (8, true, 20), (9, true, 20), (10, true, 20), (11, true, 20), (12, true, 6), (13, true, 6), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 20), (22, true, 20), (23, true, 6), (24, true, 20), (25, true, 20), (26, true, 127), (27, true, 20), (28, true, 107), (29, true, 20), (30, true, 6), (31, true, 6), (32, true, 6), (33, true, 6), (34, true, 20), (35, true, 20), (36, true, 107), (37, true, 20), (38, true, 6), (39, true, 6), (40, true, 4), (41, true, 2), (42, true, 6), (43, true, 127), (44, true, 40), (45, true, 4), (46, true, 2), (47, true, 40), (48, true, 20), (49, true, 20), (50, true, 20), (51, true, 20), (52, true, 6), (53, true, 6), (54, true, 4), (55, true, 2), (56, true, 6), (57, true, 2), (58, true, 4), (59, true, 6), (60, true, 4), (61, true, 20), (62, true, 14), (63, true, 20), (64, true, 20), (65, true, 20), (66, true, 20), (67, true, 20), (69, true, 20), (72, true, 254), (73, true, 127), (74, false, 107)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse87_subset r hr

