import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse54

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse54)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 66), (7, true, 66), (8, true, 126), (9, true, 98), (10, true, 28), (11, true, 126), (12, true, 12), (13, true, 54), (14, true, 66), (15, true, 42), (16, true, 24), (17, true, 54), (18, true, 12), (19, true, 66), (20, true, 84), (21, true, 42), (22, true, 42), (23, true, 84), (24, true, 126), (25, true, 6), (26, true, 60), (27, true, 18), (28, true, 48), (29, true, 66), (30, true, 6), (31, true, 60), (32, true, 14), (33, true, 98), (34, true, 14), (35, true, 126), (36, true, 126), (37, true, 6), (38, true, 60), (39, true, 36), (40, true, 30), (41, true, 66), (42, true, 66), (43, true, 56), (44, true, 140), (45, true, 56), (46, true, 36), (47, true, 30), (48, true, 112), (49, true, 140), (50, true, 14), (51, true, 140), (52, true, 252), (53, true, 126), (54, true, 66), (55, true, 66), (56, true, 54), (57, true, 12), (58, true, 66), (59, true, 66), (60, true, 3), (61, true, 60), (62, true, 126), (63, true, 126), (64, true, 126), (65, true, 126), (66, true, 126), (68, true, 126), (69, true, 126), (70, false, 378)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse54_subset r hr

