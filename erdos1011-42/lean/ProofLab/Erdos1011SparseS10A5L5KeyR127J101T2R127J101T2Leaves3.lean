import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 6), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 6), (18, true, 2), (19, true, 6), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 12), (26, true, 78), (27, true, 2), (28, true, 6), (29, true, 22), (30, true, 8), (31, true, 61), (32, true, 2), (33, true, 6), (34, true, 2), (35, true, 2), (36, true, 4), (37, true, 2), (38, true, 2), (39, true, 6), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 2), (47, true, 6), (48, true, 8), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 63), (53, true, 16), (54, true, 8), (55, true, 13), (56, true, 3), (57, true, 8), (58, true, 16), (59, true, 8), (60, true, 8), (61, true, 8), (62, true, 6), (63, true, 2), (64, true, 8), (65, true, 8), (66, true, 4), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, false, 12), (72, false, 78), (73, false, 22), (74, true, 61), (75, true, 2), (76, true, 2), (77, false, 6), (78, false, 63)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse3_subset r hr

