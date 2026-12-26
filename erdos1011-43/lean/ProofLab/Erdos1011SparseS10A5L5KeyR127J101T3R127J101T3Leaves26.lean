import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse26

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse26)
    (cert := [(0, true, 27), (1, true, 27), (2, true, 27), (3, true, 27), (4, true, 27), (5, true, 27), (6, true, 27), (7, true, 9), (8, true, 36), (9, true, 36), (10, true, 36), (11, true, 21), (12, true, 15), (13, true, 36), (14, true, 36), (15, true, 9), (16, true, 27), (17, true, 36), (18, true, 36), (19, true, 36), (20, true, 36), (21, true, 36), (22, true, 18), (23, true, 18), (24, true, 36), (25, true, 9), (26, true, 27), (27, true, 36), (28, true, 36), (29, true, 36), (30, true, 20), (31, true, 5), (32, true, 11), (33, true, 27), (34, true, 9), (35, true, 36), (36, true, 9), (37, true, 27), (38, true, 36), (39, true, 36), (40, true, 5), (41, true, 41), (42, true, 26), (43, true, 18), (44, true, 18), (45, true, 41), (46, true, 1), (47, true, 30), (48, true, 14), (49, true, 41), (50, true, 5), (51, true, 4), (52, true, 72), (53, true, 27), (54, true, 9), (55, true, 36), (56, true, 36), (57, true, 18), (58, true, 18), (59, true, 27), (60, true, 9), (61, true, 36), (62, true, 18), (63, true, 27), (64, true, 27), (65, true, 27), (66, true, 27), (69, false, 225), (70, false, 153), (71, false, 81), (72, false, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse26_subset r hr

