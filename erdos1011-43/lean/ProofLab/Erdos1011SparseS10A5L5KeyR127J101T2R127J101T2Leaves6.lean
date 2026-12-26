import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse6

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse6)
    (cert := [(0, true, 60), (1, true, 60), (2, true, 60), (3, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 44), (10, true, 60), (11, true, 50), (12, true, 16), (13, true, 16), (14, true, 30), (15, true, 60), (16, true, 20), (17, true, 50), (18, true, 60), (19, true, 10), (20, true, 60), (21, true, 40), (22, true, 16), (23, true, 16), (24, true, 16), (25, true, 16), (26, true, 60), (27, true, 16), (28, true, 30), (29, true, 60), (30, true, 20), (31, true, 10), (32, true, 60), (33, true, 40), (34, true, 50), (35, true, 60), (36, true, 4), (37, true, 12), (38, true, 16), (39, true, 16), (40, true, 12), (41, true, 4), (42, true, 1438), (43, true, 110), (44, true, 110), (45, true, 110), (46, true, 16), (47, true, 16), (48, true, 16), (49, true, 16), (50, true, 220), (51, true, 16), (52, true, 220), (53, true, 110), (54, true, 220), (55, true, 110), (56, true, 16), (57, true, 16), (58, true, 8), (59, true, 8), (60, true, 16), (61, true, 16), (62, true, 16), (63, true, 39), (64, true, 60), (65, true, 60), (66, true, 60), (67, true, 60), (74, true, 60), (76, false, 1438)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse6_subset r hr

