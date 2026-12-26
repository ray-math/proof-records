import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse21

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse21)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 8), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 12), (18, true, 12), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 6), (27, true, 2), (28, true, 6), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 6), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 4), (44, true, 2), (45, true, 4), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 1), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, false, 12), (61, false, 12), (62, true, 2), (64, true, 2), (66, true, 2), (67, true, 18), (68, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

