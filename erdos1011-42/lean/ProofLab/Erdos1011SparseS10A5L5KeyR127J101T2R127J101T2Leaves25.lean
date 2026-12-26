import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse25

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse25)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 28), (4, true, 6), (5, true, 4), (6, true, 6), (7, true, 2), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 36), (20, true, 36), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 22), (30, true, 6), (31, true, 22), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 22), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 12), (46, true, 6), (47, true, 12), (48, true, 2), (49, true, 4), (50, true, 12), (51, true, 6), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 3), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (62, false, 36), (63, false, 36), (64, true, 6), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 56), (70, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

