import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse37

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse37)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (8, true, 198), (9, true, 126), (10, true, 36), (11, true, 162), (12, true, 176), (13, true, 22), (14, true, 198), (15, true, 198), (16, true, 162), (17, true, 72), (18, true, 90), (19, true, 108), (20, true, 54), (21, true, 162), (22, true, 1620), (23, true, 198), (24, true, 990), (25, true, 162), (26, true, 198), (27, true, 198), (28, true, 198), (29, true, 162), (30, true, 162), (31, true, 162), (32, true, 36), (33, true, 126), (34, true, 198), (35, true, 198), (36, true, 22), (37, true, 176), (38, true, 162), (39, true, 162), (40, true, 162), (41, true, 162), (42, true, 44), (43, true, 22), (44, true, 66), (45, true, 220), (46, true, 44), (47, true, 162), (48, true, 396), (49, true, 198), (50, true, 22), (51, true, 220), (52, true, 154), (53, true, 22), (54, true, 220), (55, true, 162), (56, true, 36), (57, true, 90), (58, true, 36), (59, true, 162), (60, true, 144), (61, true, 18), (62, true, 108), (63, true, 54), (64, true, 63), (65, true, 36), (66, true, 198), (67, true, 198), (68, true, 198), (69, true, 198), (70, false, 1620), (71, true, 198), (72, false, 990)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse37_subset r hr

