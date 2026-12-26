import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse38

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse38)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 48), (8, true, 48), (9, true, 126), (10, true, 84), (11, true, 42), (12, true, 126), (13, true, 30), (14, true, 18), (15, true, 24), (16, true, 24), (17, true, 48), (18, true, 36), (19, true, 12), (20, true, 48), (21, true, 14), (22, true, 112), (23, true, 126), (24, true, 126), (25, true, 48), (26, true, 30), (27, true, 18), (28, true, 6), (29, true, 42), (30, true, 48), (31, true, 126), (32, true, 56), (33, true, 14), (34, true, 56), (35, true, 126), (36, true, 48), (37, true, 48), (38, true, 48), (39, true, 18), (40, true, 30), (41, true, 14), (42, true, 140), (43, true, 98), (44, true, 48), (45, true, 140), (46, true, 28), (47, true, 84), (48, true, 14), (49, true, 140), (50, true, 252), (51, true, 126), (52, true, 48), (53, true, 48), (54, true, 48), (55, true, 12), (56, true, 36), (57, true, 48), (58, true, 48), (59, true, 15), (60, true, 126), (61, true, 126), (62, true, 126), (63, true, 126), (66, true, 126), (67, true, 126), (68, false, 252), (69, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse38_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

