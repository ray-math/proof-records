import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse14

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse14)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 2), (3, true, 8), (4, true, 39), (5, true, 8), (6, true, 6), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 2), (13, true, 2), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 4), (22, true, 2), (23, true, 4), (24, true, 8), (25, true, 70), (26, true, 2), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 39), (31, true, 47), (32, true, 8), (33, true, 8), (34, true, 16), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 10), (40, true, 8), (41, true, 8), (42, true, 39), (43, true, 8), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 10), (49, true, 8), (50, true, 8), (51, true, 39), (52, true, 16), (53, true, 2), (54, true, 16), (55, true, 1), (56, true, 7), (57, true, 8), (58, true, 8), (59, true, 2), (60, true, 2), (61, true, 8), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 10), (66, true, 2), (67, true, 10), (68, true, 10), (69, true, 1), (70, true, 3), (71, true, 8), (72, true, 6), (73, true, 8), (74, true, 8), (75, true, 8), (76, true, 8), (77, false, 70), (78, true, 55), (79, true, 24), (81, false, 8), (83, true, 94), (84, false, 8), (85, false, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse14_subset r hr

