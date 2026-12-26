import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse103

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf103 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse103)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 60), (7, true, 60), (8, true, 126), (9, true, 70), (10, true, 56), (11, true, 126), (12, true, 48), (13, true, 12), (14, true, 6), (15, true, 54), (16, true, 60), (17, true, 60), (18, true, 60), (19, true, 126), (20, true, 70), (21, true, 56), (22, true, 126), (23, true, 24), (24, true, 6), (25, true, 30), (26, true, 60), (27, true, 48), (28, true, 6), (29, true, 6), (30, true, 60), (31, true, 126), (32, true, 42), (33, true, 84), (34, true, 126), (35, true, 36), (36, true, 24), (37, true, 60), (38, true, 60), (39, true, 60), (40, true, 14), (41, true, 140), (42, true, 14), (43, true, 84), (44, true, 42), (45, true, 18), (46, true, 98), (47, true, 140), (48, true, 14), (49, true, 14), (50, true, 140), (51, true, 252), (52, true, 126), (53, true, 60), (54, true, 60), (55, true, 60), (56, true, 60), (57, true, 18), (58, true, 42), (59, true, 60), (60, true, 3), (61, true, 126), (62, true, 126), (63, true, 126), (64, true, 126), (65, true, 126), (66, true, 126), (67, true, 126), (73, true, 126), (74, false, 630)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse103_subset r hr

