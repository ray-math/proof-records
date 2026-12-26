import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse13

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse13)
    (cert := [(0, true, 12), (1, true, 8), (2, true, 4), (3, true, 29), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 10), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 2), (13, true, 2), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 8), (22, true, 6), (23, true, 12), (24, true, 24), (25, true, 12), (26, true, 90), (27, true, 2), (28, true, 29), (29, true, 11), (30, true, 5), (31, true, 1), (32, true, 17), (33, true, 6), (34, true, 12), (35, true, 12), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 14), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 14), (49, true, 12), (50, true, 29), (51, true, 12), (52, true, 18), (53, true, 2), (54, true, 18), (55, true, 6), (56, true, 12), (57, true, 2), (58, true, 2), (59, true, 12), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 14), (64, true, 2), (65, true, 14), (66, true, 14), (67, true, 1), (68, true, 5), (69, true, 12), (70, true, 12), (71, true, 12), (72, true, 12), (73, true, 12), (74, false, 90), (75, true, 53), (76, true, 12), (77, true, 12), (78, false, 12), (79, true, 34), (80, false, 17), (81, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse13_subset r hr

