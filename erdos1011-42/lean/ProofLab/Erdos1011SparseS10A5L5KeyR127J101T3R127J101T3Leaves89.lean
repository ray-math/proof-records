import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse89

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf89 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse89)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 54), (7, true, 54), (8, true, 126), (9, true, 98), (10, true, 28), (11, true, 126), (12, true, 54), (13, true, 54), (14, true, 18), (15, true, 36), (16, true, 36), (17, true, 18), (18, true, 54), (19, true, 84), (20, true, 42), (21, true, 42), (22, true, 84), (23, true, 126), (24, true, 54), (25, true, 54), (26, true, 54), (27, true, 54), (28, true, 14), (29, true, 98), (30, true, 14), (31, true, 126), (32, true, 126), (33, true, 54), (34, true, 54), (35, true, 54), (36, true, 54), (37, true, 56), (38, true, 140), (39, true, 56), (40, true, 36), (41, true, 18), (42, true, 112), (43, true, 140), (44, true, 14), (45, true, 140), (46, true, 252), (47, true, 126), (48, true, 54), (49, true, 36), (50, true, 18), (51, true, 18), (52, true, 36), (53, true, 36), (54, true, 18), (55, true, 54), (56, true, 54), (57, true, 9), (58, true, 126), (59, true, 126), (60, true, 126), (61, true, 126), (62, true, 126), (63, true, 126), (64, true, 126), (65, false, 504), (66, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse89_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

