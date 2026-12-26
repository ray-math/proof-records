import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse102

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf102 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse102)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 54), (7, true, 54), (8, true, 126), (9, true, 126), (10, true, 126), (11, true, 18), (12, true, 36), (13, true, 36), (14, true, 18), (15, true, 54), (16, true, 54), (17, true, 54), (18, true, 126), (19, true, 14), (20, true, 112), (21, true, 126), (22, true, 54), (23, true, 54), (24, true, 54), (25, true, 36), (26, true, 18), (27, true, 42), (28, true, 84), (29, true, 70), (30, true, 56), (31, true, 126), (32, true, 54), (33, true, 54), (34, true, 18), (35, true, 36), (36, true, 54), (37, true, 140), (38, true, 98), (39, true, 14), (40, true, 36), (41, true, 18), (42, true, 70), (43, true, 28), (44, true, 14), (45, true, 140), (46, true, 14), (47, true, 140), (48, true, 252), (49, true, 126), (50, true, 54), (51, true, 54), (52, true, 36), (53, true, 18), (54, true, 54), (55, true, 18), (56, true, 36), (57, true, 54), (58, true, 9), (59, true, 126), (60, true, 126), (61, true, 126), (62, true, 126), (63, true, 126), (64, true, 126), (65, true, 126), (66, true, 126), (68, true, 126), (71, false, 756)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse102_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

