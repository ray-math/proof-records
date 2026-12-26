import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse96

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf96 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse96)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 1), (11, true, 1), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 7), (20, true, 51), (21, true, 6), (22, true, 12), (23, true, 6), (24, true, 6), (25, true, 5), (26, true, 1), (27, true, 57), (28, true, 45), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 6), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 7), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 3), (46, true, 4), (47, true, 3), (48, true, 3), (49, true, 3), (50, true, 1), (51, true, 3), (52, true, 6), (53, true, 3), (54, true, 6), (55, true, 1), (56, true, 1), (57, true, 7), (58, true, 1), (59, true, 1), (60, true, 7), (61, true, 1), (62, true, 7), (63, true, 4), (64, true, 3), (65, true, 1), (66, true, 2), (67, true, 6), (68, true, 6), (69, true, 6), (70, true, 6), (72, true, 12), (73, true, 69), (74, true, 5), (76, false, 45), (77, false, 6), (78, true, 57)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse96_subset r hr

