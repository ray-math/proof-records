import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse66

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse66)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 54), (8, true, 54), (9, true, 126), (10, true, 84), (11, true, 42), (12, true, 126), (13, true, 36), (14, true, 18), (15, true, 18), (16, true, 36), (17, true, 54), (18, true, 18), (19, true, 36), (20, true, 54), (21, true, 14), (22, true, 112), (23, true, 126), (24, true, 126), (25, true, 54), (26, true, 36), (27, true, 18), (28, true, 54), (29, true, 54), (30, true, 126), (31, true, 56), (32, true, 14), (33, true, 56), (34, true, 126), (35, true, 54), (36, true, 36), (37, true, 18), (38, true, 54), (39, true, 54), (40, true, 14), (41, true, 140), (42, true, 98), (43, true, 54), (44, true, 140), (45, true, 28), (46, true, 84), (47, true, 14), (48, true, 140), (49, true, 252), (50, true, 126), (51, true, 36), (52, true, 18), (53, true, 54), (54, true, 54), (55, true, 18), (56, true, 36), (57, true, 18), (58, true, 36), (59, true, 54), (60, true, 9), (61, true, 126), (62, true, 126), (63, true, 126), (64, true, 126), (65, true, 126), (67, false, 378), (69, true, 126), (70, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse66_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

