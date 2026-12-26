import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse20

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse20)
    (cert := [(0, true, 21), (1, true, 21), (2, true, 21), (3, true, 21), (4, true, 65), (5, true, 89), (6, true, 21), (7, true, 86), (8, true, 21), (9, true, 21), (10, true, 3), (11, true, 21), (12, true, 3), (13, true, 6), (14, true, 18), (15, true, 24), (16, true, 4), (17, true, 12), (18, true, 8), (19, true, 21), (20, true, 3), (21, true, 3), (22, true, 21), (23, true, 21), (24, true, 3), (25, true, 6), (26, true, 18), (27, true, 15), (28, true, 9), (29, true, 75), (30, true, 394), (31, true, 24), (32, true, 3), (33, true, 21), (34, true, 21), (35, true, 24), (36, true, 24), (37, true, 24), (38, true, 65), (39, true, 24), (40, true, 24), (41, true, 24), (42, true, 24), (43, true, 24), (44, true, 21), (45, true, 3), (46, true, 9), (47, true, 15), (48, true, 21), (49, true, 3), (50, true, 24), (51, true, 24), (52, true, 24), (53, true, 24), (54, true, 48), (55, true, 24), (56, true, 48), (57, true, 14), (58, true, 10), (59, true, 10), (60, true, 38), (61, true, 24), (62, true, 24), (63, true, 24), (64, true, 24), (65, true, 24), (66, true, 21), (67, true, 3), (68, true, 12), (69, true, 21), (70, true, 21), (71, true, 21), (72, true, 21), (73, false, 75), (74, false, 394), (75, true, 21), (77, true, 24), (78, false, 3), (79, true, 21), (80, false, 65)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse20_subset r hr

