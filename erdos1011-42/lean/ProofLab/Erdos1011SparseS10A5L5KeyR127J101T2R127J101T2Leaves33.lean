import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse33

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse33)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 28), (4, true, 6), (5, true, 4), (6, true, 6), (7, true, 2), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 18), (20, true, 30), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 24), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 22), (31, true, 6), (32, true, 22), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 22), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 12), (47, true, 6), (48, true, 12), (49, true, 2), (50, true, 4), (51, true, 12), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 3), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (63, false, 18), (64, false, 30), (66, true, 6), (67, false, 24), (68, true, 12), (69, true, 6), (70, true, 56), (71, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse33_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

