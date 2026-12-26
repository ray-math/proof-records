import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse25

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse25)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 4), (18, true, 20), (19, true, 2), (20, true, 2), (21, true, 40), (22, true, 2), (23, true, 18), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 4), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 4), (41, true, 2), (42, true, 20), (43, true, 2), (44, true, 2), (45, true, 1), (46, true, 2), (47, true, 2), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 2), (53, true, 2), (54, true, 4), (55, true, 2), (56, true, 2), (57, true, 4), (58, true, 2), (59, true, 4), (60, true, 4), (61, true, 1), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, false, 40), (67, true, 24), (68, true, 2), (73, true, 24), (74, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse25_subset r hr

