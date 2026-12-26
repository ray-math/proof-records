import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse27

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse27)
    (cert := [(0, true, 27), (1, true, 27), (2, true, 27), (3, true, 27), (4, true, 27), (5, true, 27), (6, true, 9), (7, true, 36), (8, true, 36), (9, true, 36), (10, true, 36), (11, true, 36), (12, true, 36), (13, true, 18), (14, true, 18), (15, true, 36), (16, true, 36), (17, true, 36), (18, true, 36), (19, true, 10), (20, true, 26), (21, true, 9), (22, true, 27), (23, true, 36), (24, true, 27), (25, true, 9), (26, true, 36), (27, true, 36), (28, true, 11), (29, true, 25), (30, true, 5), (31, true, 15), (32, true, 16), (33, true, 36), (34, true, 36), (35, true, 9), (36, true, 27), (37, true, 36), (38, true, 36), (39, true, 41), (40, true, 26), (41, true, 5), (42, true, 27), (43, true, 9), (44, true, 31), (45, true, 41), (46, true, 14), (47, true, 41), (48, true, 5), (49, true, 4), (50, true, 72), (51, true, 27), (52, true, 9), (53, true, 36), (54, true, 36), (55, true, 9), (56, true, 27), (57, true, 27), (58, true, 9), (59, true, 36), (60, true, 18), (61, true, 27), (62, true, 27), (63, true, 27), (64, true, 27), (65, true, 27), (68, false, 117), (69, false, 297), (70, false, 45), (71, true, 18), (72, false, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse27_subset r hr

