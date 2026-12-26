import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse88

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf88 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse88)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 180), (7, true, 180), (8, true, 198), (9, true, 154), (10, true, 44), (11, true, 198), (12, true, 180), (13, true, 18), (14, true, 162), (15, true, 180), (16, true, 180), (17, true, 180), (18, true, 132), (19, true, 66), (20, true, 66), (21, true, 132), (22, true, 198), (23, true, 180), (24, true, 180), (25, true, 180), (26, true, 180), (27, true, 22), (28, true, 154), (29, true, 22), (30, true, 198), (31, true, 198), (32, true, 18), (33, true, 162), (34, true, 90), (35, true, 18), (36, true, 54), (37, true, 18), (38, true, 180), (39, true, 144), (40, true, 36), (41, true, 88), (42, true, 220), (43, true, 88), (44, true, 180), (45, true, 176), (46, true, 220), (47, true, 22), (48, true, 220), (49, true, 396), (50, true, 198), (51, true, 180), (52, true, 180), (53, true, 18), (54, true, 108), (55, true, 54), (56, true, 36), (57, true, 144), (58, true, 180), (59, true, 81), (60, true, 18), (61, true, 198), (62, true, 198), (63, true, 198), (64, true, 198), (65, true, 198), (66, true, 198), (67, true, 198), (68, false, 792), (69, false, 1800)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse88_subset r hr

