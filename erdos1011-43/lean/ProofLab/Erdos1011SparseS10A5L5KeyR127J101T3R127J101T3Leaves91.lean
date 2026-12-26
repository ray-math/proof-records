import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse91

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf91 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse91)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 6), (8, true, 54), (9, true, 60), (10, true, 126), (11, true, 84), (12, true, 42), (13, true, 126), (14, true, 48), (15, true, 12), (16, true, 6), (17, true, 54), (18, true, 60), (19, true, 60), (20, true, 60), (21, true, 14), (22, true, 112), (23, true, 126), (24, true, 126), (25, true, 60), (26, true, 12), (27, true, 48), (28, true, 60), (29, true, 60), (30, true, 126), (31, true, 56), (32, true, 14), (33, true, 56), (34, true, 126), (35, true, 60), (36, true, 18), (37, true, 42), (38, true, 60), (39, true, 60), (40, true, 14), (41, true, 140), (42, true, 98), (43, true, 60), (44, true, 140), (45, true, 28), (46, true, 84), (47, true, 14), (48, true, 140), (49, true, 252), (50, true, 126), (51, true, 54), (52, true, 6), (53, true, 60), (54, true, 60), (55, true, 24), (56, true, 6), (57, true, 30), (58, true, 24), (59, true, 36), (60, true, 60), (61, true, 3), (62, true, 126), (63, true, 126), (64, true, 126), (65, true, 126), (66, true, 126), (67, true, 126), (68, true, 126), (71, false, 630)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse91_subset r hr

