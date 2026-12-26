import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse48

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse48)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 20), (8, true, 2), (9, true, 18), (10, true, 22), (11, true, 22), (12, true, 22), (13, true, 20), (14, true, 2), (15, true, 18), (16, true, 20), (17, true, 10), (18, true, 8), (19, true, 2), (20, true, 178), (21, true, 22), (22, true, 22), (23, true, 88), (24, true, 20), (25, true, 22), (26, true, 22), (27, true, 22), (28, true, 66), (29, true, 20), (30, true, 20), (31, true, 20), (32, true, 12), (33, true, 2), (34, true, 6), (35, true, 22), (36, true, 22), (37, true, 22), (38, true, 20), (39, true, 20), (40, true, 20), (41, true, 20), (42, true, 22), (43, true, 22), (44, true, 20), (45, true, 22), (46, true, 22), (47, true, 22), (48, true, 44), (49, true, 22), (50, true, 20), (51, true, 4), (52, true, 14), (53, true, 2), (54, true, 20), (55, true, 4), (56, true, 16), (57, true, 20), (58, true, 9), (59, true, 2), (60, true, 22), (61, true, 22), (62, true, 22), (63, true, 22), (64, false, 178), (65, true, 22), (68, true, 22), (69, true, 110), (70, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse48_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

