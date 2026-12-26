import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse92

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse92)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 1), (9, true, 1), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 7), (18, true, 51), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 5), (24, true, 1), (25, true, 45), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 6), (30, true, 51), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 7), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 6), (44, true, 1), (45, true, 6), (46, true, 3), (47, true, 1), (48, true, 3), (49, true, 6), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 1), (54, true, 1), (55, true, 7), (56, true, 1), (57, true, 1), (58, true, 7), (59, true, 1), (60, true, 7), (61, true, 5), (62, true, 2), (63, true, 1), (64, true, 2), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 6), (71, true, 12), (72, true, 63), (73, true, 5), (75, false, 45), (76, true, 57)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse92_subset r hr

