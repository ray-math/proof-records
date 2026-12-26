import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse12

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse12)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 98), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 98), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 6), (12, true, 6), (13, true, 14), (14, true, 14), (15, true, 14), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 8), (21, true, 8), (22, true, 2), (23, true, 2), (24, true, 120), (25, true, 160), (26, true, 6), (27, true, 98), (28, true, 56), (29, true, 14), (30, true, 84), (31, true, 14), (32, true, 14), (33, true, 134), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 20), (39, true, 14), (40, true, 14), (41, true, 14), (42, true, 2), (43, true, 4), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 20), (48, true, 14), (49, true, 84), (50, true, 28), (51, true, 6), (52, true, 28), (53, true, 14), (54, true, 14), (55, true, 14), (56, true, 14), (57, true, 6), (58, true, 6), (59, true, 20), (60, true, 6), (61, true, 6), (62, true, 20), (63, true, 6), (64, true, 20), (65, true, 20), (66, true, 6), (67, true, 1), (68, true, 14), (69, true, 134), (70, true, 14), (71, true, 14), (72, false, 160), (73, true, 98), (74, true, 148), (77, true, 140), (78, false, 84), (79, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse12_subset r hr

