import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse16

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse16)
    (cert := [(0, true, 120), (1, true, 120), (2, true, 120), (3, true, 120), (4, true, 120), (5, true, 120), (6, true, 120), (7, true, 120), (8, true, 120), (9, true, 120), (10, true, 150), (11, true, 32), (12, true, 32), (13, true, 120), (14, true, 120), (15, true, 30), (16, true, 120), (17, true, 90), (18, true, 60), (19, true, 120), (20, true, 120), (21, true, 30), (22, true, 32), (23, true, 32), (24, true, 32), (25, true, 16), (26, true, 16), (27, true, 150), (28, true, 120), (29, true, 32), (30, true, 32), (31, true, 2980), (32, true, 270), (33, true, 270), (34, true, 270), (35, true, 32), (36, true, 32), (37, true, 24), (38, true, 8), (39, true, 32), (40, true, 270), (41, true, 30), (42, true, 120), (43, true, 120), (44, true, 270), (45, true, 32), (46, true, 24), (47, true, 8), (48, true, 32), (49, true, 8), (50, true, 24), (51, true, 540), (52, true, 32), (53, true, 540), (54, true, 270), (55, true, 540), (56, true, 270), (57, true, 32), (58, true, 32), (59, true, 32), (60, true, 32), (61, true, 32), (62, true, 32), (63, true, 103), (64, true, 120), (65, true, 120), (66, true, 120), (67, true, 120), (70, true, 120), (73, false, 150), (74, false, 32), (75, false, 2980)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse16_subset r hr

