import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse51

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse51)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 16), (8, true, 2), (9, true, 2), (10, true, 4), (11, true, 14), (12, true, 2), (13, true, 22), (14, true, 22), (15, true, 22), (16, true, 6), (17, true, 14), (18, true, 18), (19, true, 2), (20, true, 20), (21, true, 20), (22, true, 178), (23, true, 22), (24, true, 110), (25, true, 110), (26, true, 20), (27, true, 22), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 88), (32, true, 22), (33, true, 20), (34, true, 20), (35, true, 20), (36, true, 8), (37, true, 12), (38, true, 22), (39, true, 22), (40, true, 22), (41, true, 88), (42, true, 20), (43, true, 20), (44, true, 20), (45, true, 10), (46, true, 10), (47, true, 88), (48, true, 44), (49, true, 20), (50, true, 22), (51, true, 22), (52, true, 22), (53, true, 44), (54, true, 22), (55, true, 20), (56, true, 8), (57, true, 12), (58, true, 20), (59, true, 20), (60, true, 20), (61, true, 9), (62, true, 2), (63, true, 22), (64, true, 22), (65, true, 22), (66, true, 22), (67, false, 178), (68, true, 22), (70, true, 110), (71, true, 22), (72, true, 110), (74, true, 110), (75, true, 88), (76, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse51_subset r hr

