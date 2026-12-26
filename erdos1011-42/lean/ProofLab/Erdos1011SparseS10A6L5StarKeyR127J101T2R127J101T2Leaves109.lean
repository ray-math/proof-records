import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse109

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf109 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse109)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 1), (10, true, 1), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 7), (19, true, 6), (20, true, 6), (21, true, 50), (22, true, 6), (23, true, 6), (24, true, 1), (25, true, 51), (26, true, 45), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 6), (31, true, 6), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 7), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 4), (45, true, 2), (46, true, 1), (47, true, 3), (48, true, 6), (49, true, 1), (50, true, 3), (51, true, 6), (52, true, 6), (53, true, 3), (54, true, 1), (55, true, 1), (56, true, 7), (57, true, 1), (58, true, 1), (59, true, 7), (60, true, 1), (61, true, 7), (62, true, 4), (63, true, 3), (64, true, 1), (65, true, 2), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 6), (71, true, 50), (72, true, 12), (74, true, 51), (75, false, 45), (76, true, 12), (79, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse109_subset r hr

