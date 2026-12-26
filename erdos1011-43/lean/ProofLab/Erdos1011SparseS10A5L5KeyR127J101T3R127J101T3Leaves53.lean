import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse53

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse53)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 54), (7, true, 54), (8, true, 126), (9, true, 126), (10, true, 126), (11, true, 18), (12, true, 36), (13, true, 54), (14, true, 54), (15, true, 36), (16, true, 18), (17, true, 54), (18, true, 126), (19, true, 112), (20, true, 14), (21, true, 126), (22, true, 54), (23, true, 54), (24, true, 54), (25, true, 18), (26, true, 36), (27, true, 126), (28, true, 126), (29, true, 126), (30, true, 54), (31, true, 18), (32, true, 36), (33, true, 54), (34, true, 18), (35, true, 36), (36, true, 14), (37, true, 14), (38, true, 140), (39, true, 14), (40, true, 70), (41, true, 18), (42, true, 18), (43, true, 18), (44, true, 28), (45, true, 14), (46, true, 140), (47, true, 70), (48, true, 14), (49, true, 140), (50, true, 252), (51, true, 126), (52, true, 36), (53, true, 18), (54, true, 54), (55, true, 54), (56, true, 54), (57, true, 54), (58, true, 54), (59, true, 9), (60, true, 126), (61, true, 126), (62, true, 126), (63, true, 126), (64, true, 126), (66, true, 126), (67, false, 252), (68, true, 126), (69, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse53_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

