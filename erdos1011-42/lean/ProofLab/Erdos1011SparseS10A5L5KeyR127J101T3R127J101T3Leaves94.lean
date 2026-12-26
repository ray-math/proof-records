import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse94

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf94 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse94)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 6), (7, true, 54), (8, true, 54), (9, true, 6), (10, true, 126), (11, true, 70), (12, true, 56), (13, true, 126), (14, true, 42), (15, true, 18), (16, true, 12), (17, true, 48), (18, true, 60), (19, true, 60), (20, true, 54), (21, true, 6), (22, true, 126), (23, true, 70), (24, true, 56), (25, true, 126), (26, true, 42), (27, true, 12), (28, true, 6), (29, true, 48), (30, true, 12), (31, true, 60), (32, true, 60), (33, true, 126), (34, true, 42), (35, true, 84), (36, true, 126), (37, true, 60), (38, true, 60), (39, true, 60), (40, true, 60), (41, true, 14), (42, true, 140), (43, true, 14), (44, true, 84), (45, true, 24), (46, true, 36), (47, true, 98), (48, true, 140), (49, true, 14), (50, true, 14), (51, true, 140), (52, true, 252), (53, true, 126), (54, true, 60), (55, true, 60), (56, true, 60), (57, true, 60), (58, true, 60), (59, true, 60), (60, true, 3), (61, true, 126), (62, true, 126), (63, true, 126), (64, true, 126), (65, true, 126), (66, true, 126), (67, true, 126), (68, true, 126), (74, false, 630)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse94_subset r hr

