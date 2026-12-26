import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse23

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse23)
    (cert := [(0, true, 60), (1, true, 60), (2, true, 60), (3, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 50), (11, true, 16), (12, true, 16), (13, true, 60), (14, true, 50), (15, true, 60), (16, true, 30), (17, true, 20), (18, true, 60), (19, true, 10), (20, true, 40), (21, true, 16), (22, true, 16), (23, true, 4), (24, true, 12), (25, true, 16), (26, true, 16), (27, true, 60), (28, true, 60), (29, true, 16), (30, true, 1350), (31, true, 110), (32, true, 110), (33, true, 110), (34, true, 16), (35, true, 16), (36, true, 12), (37, true, 4), (38, true, 16), (39, true, 10), (40, true, 60), (41, true, 40), (42, true, 30), (43, true, 60), (44, true, 20), (45, true, 50), (46, true, 60), (47, true, 16), (48, true, 4), (49, true, 12), (50, true, 4), (51, true, 12), (52, true, 16), (53, true, 220), (54, true, 16), (55, true, 220), (56, true, 110), (57, true, 220), (58, true, 110), (59, true, 16), (60, true, 16), (61, true, 16), (62, true, 16), (63, true, 16), (64, true, 16), (65, true, 39), (66, true, 60), (67, true, 60), (68, true, 60), (69, true, 60), (70, false, 16), (72, true, 60), (75, true, 60), (76, false, 1350)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse23_subset r hr

