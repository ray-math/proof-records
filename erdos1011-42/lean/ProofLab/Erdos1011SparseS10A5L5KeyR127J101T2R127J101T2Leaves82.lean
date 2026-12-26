import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse82

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf82 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse82)
    (cert := [(0, true, 10), (1, true, 3), (2, true, 10), (3, true, 87), (4, true, 7), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 3), (9, true, 7), (10, true, 10), (11, true, 3), (12, true, 3), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 10), (21, true, 104), (22, true, 10), (23, true, 87), (24, true, 17), (25, true, 17), (26, true, 3), (27, true, 67), (28, true, 77), (29, true, 10), (30, true, 77), (31, true, 10), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 1), (40, true, 2), (41, true, 1), (42, true, 2), (43, true, 3), (44, true, 3), (45, true, 10), (46, true, 10), (47, true, 3), (48, true, 20), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 3), (54, true, 3), (55, true, 3), (56, true, 2), (57, true, 1), (58, true, 2), (59, true, 1), (60, true, 3), (61, true, 2), (62, true, 7), (63, true, 10), (64, true, 10), (65, true, 10), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 104), (70, true, 10), (71, true, 134), (72, true, 17), (73, false, 77), (74, false, 17), (75, true, 87)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse82_subset r hr

