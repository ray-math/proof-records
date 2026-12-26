import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse28

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse28)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 9), (3, true, 37), (4, true, 58), (5, true, 9), (6, true, 9), (7, true, 9), (8, true, 3), (9, true, 9), (10, true, 3), (11, true, 3), (12, true, 9), (13, true, 12), (14, true, 8), (15, true, 4), (16, true, 9), (17, true, 3), (18, true, 3), (19, true, 9), (20, true, 9), (21, true, 3), (22, true, 6), (23, true, 6), (24, true, 3), (25, true, 9), (26, true, 3), (27, true, 133), (28, true, 21), (29, true, 12), (30, true, 9), (31, true, 9), (32, true, 46), (33, true, 75), (34, true, 12), (35, true, 12), (36, true, 12), (37, true, 37), (38, true, 12), (39, true, 12), (40, true, 12), (41, true, 12), (42, true, 12), (43, true, 9), (44, true, 3), (45, true, 9), (46, true, 3), (47, true, 9), (48, true, 3), (49, true, 12), (50, true, 12), (51, true, 12), (52, true, 12), (53, true, 24), (54, true, 12), (55, true, 24), (56, true, 10), (57, true, 2), (58, true, 2), (59, true, 22), (60, true, 12), (61, true, 12), (62, true, 12), (63, true, 12), (64, true, 12), (65, true, 12), (66, true, 6), (67, true, 9), (68, true, 9), (69, true, 9), (70, true, 9), (71, true, 9), (72, false, 3), (73, false, 133), (74, true, 9), (75, true, 55), (76, false, 75), (77, false, 12), (78, true, 21), (79, false, 37)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse28_subset r hr

