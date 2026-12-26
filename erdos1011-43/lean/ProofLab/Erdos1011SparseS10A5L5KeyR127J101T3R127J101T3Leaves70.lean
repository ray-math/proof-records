import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse70

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf70 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse70)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 60), (8, true, 60), (9, true, 126), (10, true, 84), (11, true, 42), (12, true, 126), (13, true, 12), (14, true, 48), (15, true, 36), (16, true, 24), (17, true, 60), (18, true, 60), (19, true, 48), (20, true, 12), (21, true, 14), (22, true, 112), (23, true, 126), (24, true, 126), (25, true, 54), (26, true, 6), (27, true, 54), (28, true, 6), (29, true, 60), (30, true, 60), (31, true, 126), (32, true, 56), (33, true, 14), (34, true, 56), (35, true, 126), (36, true, 60), (37, true, 54), (38, true, 6), (39, true, 60), (40, true, 60), (41, true, 14), (42, true, 140), (43, true, 98), (44, true, 60), (45, true, 140), (46, true, 28), (47, true, 84), (48, true, 14), (49, true, 140), (50, true, 252), (51, true, 126), (52, true, 6), (53, true, 54), (54, true, 60), (55, true, 30), (56, true, 24), (57, true, 6), (58, true, 60), (59, true, 60), (60, true, 60), (61, true, 3), (62, true, 126), (63, true, 126), (64, true, 126), (65, true, 126), (66, true, 126), (68, true, 126), (69, true, 126), (71, false, 504)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse70_subset r hr

