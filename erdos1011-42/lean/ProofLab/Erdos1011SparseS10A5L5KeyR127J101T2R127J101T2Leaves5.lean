import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse5

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse5)
    (cert := [(0, true, 27), (1, true, 27), (2, true, 27), (3, true, 27), (4, true, 27), (5, true, 27), (6, true, 9), (7, true, 27), (8, true, 9), (9, true, 9), (10, true, 27), (11, true, 28), (12, true, 8), (13, true, 28), (14, true, 8), (15, true, 36), (16, true, 9), (17, true, 27), (18, true, 27), (19, true, 9), (20, true, 18), (21, true, 18), (22, true, 9), (23, true, 27), (24, true, 18), (25, true, 333), (26, true, 27), (27, true, 135), (28, true, 81), (29, true, 36), (30, true, 36), (31, true, 4), (32, true, 32), (33, true, 117), (34, true, 36), (35, true, 36), (36, true, 36), (37, true, 36), (38, true, 20), (39, true, 16), (40, true, 24), (41, true, 12), (42, true, 27), (43, true, 9), (44, true, 36), (45, true, 36), (46, true, 36), (47, true, 36), (48, true, 19), (49, true, 53), (50, true, 36), (51, true, 28), (52, true, 20), (53, true, 24), (54, true, 1), (55, true, 28), (56, true, 9), (57, true, 72), (58, true, 36), (59, true, 36), (60, true, 36), (61, true, 9), (62, true, 27), (63, true, 36), (64, true, 36), (65, true, 18), (66, true, 27), (67, true, 27), (68, true, 27), (69, true, 27), (70, false, 18), (71, false, 333), (72, false, 81), (76, true, 162), (77, false, 153)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse5_subset r hr

