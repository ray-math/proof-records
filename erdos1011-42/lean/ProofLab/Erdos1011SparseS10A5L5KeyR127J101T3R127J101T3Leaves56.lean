import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse56

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf56 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse56)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 66), (7, true, 66), (8, true, 126), (9, true, 84), (10, true, 42), (11, true, 126), (12, true, 48), (13, true, 18), (14, true, 24), (15, true, 42), (16, true, 66), (17, true, 66), (18, true, 66), (19, true, 14), (20, true, 112), (21, true, 126), (22, true, 126), (23, true, 66), (24, true, 12), (25, true, 54), (26, true, 66), (27, true, 66), (28, true, 126), (29, true, 56), (30, true, 14), (31, true, 56), (32, true, 126), (33, true, 60), (34, true, 6), (35, true, 12), (36, true, 54), (37, true, 66), (38, true, 60), (39, true, 6), (40, true, 14), (41, true, 140), (42, true, 98), (43, true, 66), (44, true, 140), (45, true, 28), (46, true, 84), (47, true, 14), (48, true, 140), (49, true, 252), (50, true, 126), (51, true, 18), (52, true, 48), (53, true, 6), (54, true, 60), (55, true, 36), (56, true, 30), (57, true, 6), (58, true, 60), (59, true, 66), (60, true, 3), (61, true, 60), (62, true, 126), (63, true, 126), (64, true, 126), (65, true, 126), (66, true, 126), (68, true, 126), (70, true, 126), (72, false, 378)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse56_subset r hr

