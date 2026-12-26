import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse50

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse50)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 14), (10, true, 14), (11, true, 22), (12, true, 22), (13, true, 22), (14, true, 6), (15, true, 8), (16, true, 14), (17, true, 2), (18, true, 12), (19, true, 6), (20, true, 8), (21, true, 140), (22, true, 22), (23, true, 22), (24, true, 22), (25, true, 14), (26, true, 154), (27, true, 22), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 22), (32, true, 14), (33, true, 14), (34, true, 14), (35, true, 6), (36, true, 8), (37, true, 22), (38, true, 22), (39, true, 22), (40, true, 14), (41, true, 14), (42, true, 14), (43, true, 8), (44, true, 6), (45, true, 132), (46, true, 44), (47, true, 14), (48, true, 44), (49, true, 22), (50, true, 44), (51, true, 22), (52, true, 14), (53, true, 4), (54, true, 10), (55, true, 14), (56, true, 14), (57, true, 14), (58, true, 3), (59, true, 8), (60, true, 22), (61, true, 22), (62, true, 22), (63, true, 22), (64, true, 22), (65, false, 140), (66, true, 22), (69, true, 154), (70, true, 44), (72, true, 44), (73, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse50_subset r hr

