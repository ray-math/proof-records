import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse20

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse20)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 180), (7, true, 180), (8, true, 198), (9, true, 198), (10, true, 198), (11, true, 18), (12, true, 162), (13, true, 180), (14, true, 180), (15, true, 180), (16, true, 180), (17, true, 198), (18, true, 176), (19, true, 22), (20, true, 198), (21, true, 162), (22, true, 18), (23, true, 36), (24, true, 18), (25, true, 72), (26, true, 54), (27, true, 180), (28, true, 18), (29, true, 18), (30, true, 144), (31, true, 198), (32, true, 198), (33, true, 198), (34, true, 180), (35, true, 180), (36, true, 180), (37, true, 180), (38, true, 22), (39, true, 22), (40, true, 220), (41, true, 22), (42, true, 110), (43, true, 180), (44, true, 44), (45, true, 22), (46, true, 220), (47, true, 110), (48, true, 22), (49, true, 220), (50, true, 396), (51, true, 198), (52, true, 180), (53, true, 36), (54, true, 126), (55, true, 18), (56, true, 180), (57, true, 180), (58, true, 180), (59, true, 81), (60, true, 18), (61, true, 198), (62, true, 198), (63, true, 198), (64, true, 198), (65, false, 1602), (66, true, 198), (67, true, 198), (70, false, 396)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse20_subset r hr

