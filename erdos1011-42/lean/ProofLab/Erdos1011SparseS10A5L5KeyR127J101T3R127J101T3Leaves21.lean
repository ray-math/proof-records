import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse21

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse21)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 180), (7, true, 180), (8, true, 198), (9, true, 132), (10, true, 66), (11, true, 198), (12, true, 18), (13, true, 126), (14, true, 36), (15, true, 180), (16, true, 180), (17, true, 180), (18, true, 180), (19, true, 22), (20, true, 176), (21, true, 198), (22, true, 198), (23, true, 36), (24, true, 72), (25, true, 72), (26, true, 162), (27, true, 18), (28, true, 162), (29, true, 18), (30, true, 180), (31, true, 198), (32, true, 88), (33, true, 22), (34, true, 88), (35, true, 198), (36, true, 36), (37, true, 18), (38, true, 126), (39, true, 180), (40, true, 180), (41, true, 180), (42, true, 22), (43, true, 220), (44, true, 154), (45, true, 180), (46, true, 220), (47, true, 44), (48, true, 132), (49, true, 22), (50, true, 220), (51, true, 396), (52, true, 198), (53, true, 180), (54, true, 162), (55, true, 18), (56, true, 180), (57, true, 180), (58, true, 180), (59, true, 81), (60, true, 18), (61, true, 198), (62, true, 198), (63, true, 198), (64, true, 198), (65, false, 1602), (66, true, 198), (67, true, 198), (70, true, 198), (71, false, 594)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse21_subset r hr

