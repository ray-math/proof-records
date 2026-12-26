import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse6

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse6)
    (cert := [(0, true, 21), (1, true, 21), (2, true, 21), (3, true, 21), (4, true, 21), (5, true, 21), (6, true, 21), (7, true, 21), (8, true, 21), (9, true, 12), (10, true, 3), (11, true, 9), (12, true, 42), (13, true, 42), (14, true, 21), (15, true, 21), (16, true, 9), (17, true, 3), (18, true, 12), (19, true, 12), (20, true, 12), (21, true, 9), (22, true, 18), (23, true, 18), (24, true, 9), (25, true, 72), (26, true, 390), (27, true, 12), (28, true, 42), (29, true, 42), (30, true, 21), (31, true, 93), (32, true, 12), (33, true, 12), (34, true, 12), (35, true, 12), (36, true, 54), (37, true, 7), (38, true, 35), (39, true, 7), (40, true, 35), (41, true, 12), (42, true, 12), (43, true, 12), (44, true, 12), (45, true, 54), (46, true, 7), (47, true, 14), (48, true, 49), (49, true, 14), (50, true, 9), (51, true, 3), (52, true, 7), (53, true, 35), (54, true, 42), (55, true, 28), (56, true, 49), (57, true, 14), (58, true, 7), (59, true, 21), (60, true, 12), (61, true, 12), (62, true, 54), (63, true, 12), (64, true, 12), (65, true, 54), (66, true, 12), (67, true, 54), (68, true, 54), (69, true, 12), (70, true, 9), (71, true, 21), (72, true, 93), (73, true, 21), (74, false, 390), (76, true, 114), (77, false, 42), (78, false, 42), (79, false, 84), (80, false, 21), (81, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse6_subset r hr

