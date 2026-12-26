import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse71

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf71 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse71)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 6), (10, true, 10), (11, true, 4), (12, true, 12), (13, true, 22), (14, true, 22), (15, true, 22), (16, true, 16), (17, true, 14), (18, true, 2), (19, true, 16), (20, true, 6), (21, true, 10), (22, true, 22), (23, true, 138), (24, true, 16), (25, true, 22), (26, true, 110), (27, true, 22), (28, true, 16), (29, true, 16), (30, true, 16), (31, true, 16), (32, true, 22), (33, true, 22), (34, true, 22), (35, true, 110), (36, true, 22), (37, true, 16), (38, true, 16), (39, true, 6), (40, true, 10), (41, true, 16), (42, true, 88), (43, true, 22), (44, true, 22), (45, true, 16), (46, true, 44), (47, true, 22), (48, true, 22), (49, true, 22), (50, true, 22), (51, true, 16), (52, true, 16), (53, true, 8), (54, true, 2), (55, true, 6), (56, true, 16), (57, true, 16), (58, true, 5), (59, true, 6), (60, true, 22), (61, true, 22), (62, true, 22), (63, true, 22), (64, true, 22), (66, false, 138), (71, true, 88), (72, true, 132), (74, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse71_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

