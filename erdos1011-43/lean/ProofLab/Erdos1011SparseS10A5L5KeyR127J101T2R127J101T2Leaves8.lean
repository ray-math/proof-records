import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse8

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse8)
    (cert := [(0, true, 27), (1, true, 27), (2, true, 27), (3, true, 27), (4, true, 27), (5, true, 27), (6, true, 27), (7, true, 9), (8, true, 27), (9, true, 9), (10, true, 9), (11, true, 27), (12, true, 19), (13, true, 17), (14, true, 28), (15, true, 8), (16, true, 36), (17, true, 18), (18, true, 18), (19, true, 27), (20, true, 9), (21, true, 27), (22, true, 9), (23, true, 27), (24, true, 9), (25, true, 18), (26, true, 81), (27, true, 135), (28, true, 27), (29, true, 333), (30, true, 36), (31, true, 28), (32, true, 8), (33, true, 8), (34, true, 28), (35, true, 27), (36, true, 9), (37, true, 36), (38, true, 36), (39, true, 36), (40, true, 36), (41, true, 36), (42, true, 36), (43, true, 117), (44, true, 36), (45, true, 36), (46, true, 36), (47, true, 36), (48, true, 20), (49, true, 52), (50, true, 36), (51, true, 20), (52, true, 20), (53, true, 11), (54, true, 21), (55, true, 1), (56, true, 28), (57, true, 9), (58, true, 72), (59, true, 36), (60, true, 36), (61, true, 36), (62, true, 9), (63, true, 27), (64, true, 36), (65, true, 36), (66, true, 18), (67, true, 27), (68, true, 27), (69, true, 27), (70, false, 18), (71, false, 81), (72, false, 333), (75, true, 135), (76, true, 27), (80, false, 153)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse8_subset r hr

