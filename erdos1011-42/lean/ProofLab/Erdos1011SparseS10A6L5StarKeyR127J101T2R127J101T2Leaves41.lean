import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse41)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 50), (8, true, 30), (9, true, 20), (10, true, 42), (11, true, 14), (12, true, 28), (13, true, 42), (14, true, 20), (15, true, 30), (16, true, 50), (17, true, 50), (18, true, 50), (19, true, 20), (20, true, 40), (21, true, 20), (22, true, 40), (23, true, 540), (24, true, 540), (25, true, 250), (26, true, 50), (27, true, 14), (28, true, 28), (29, true, 42), (30, true, 50), (31, true, 50), (32, true, 70), (33, true, 56), (34, true, 28), (35, true, 70), (36, true, 1400), (37, true, 56), (38, true, 50), (39, true, 50), (40, true, 120), (41, true, 42), (42, true, 42), (43, true, 42), (44, true, 50), (45, true, 50), (46, true, 50), (47, true, 50), (48, true, 120), (49, true, 56), (50, true, 56), (51, true, 50), (52, true, 28), (53, true, 14), (54, true, 70), (55, true, 14), (56, true, 14), (57, true, 28), (58, true, 70), (59, true, 14), (60, true, 50), (61, true, 50), (62, true, 120), (63, true, 50), (64, true, 50), (65, true, 120), (66, true, 50), (67, true, 120), (68, true, 120), (69, true, 7), (70, true, 8), (71, true, 20), (72, true, 610), (73, true, 70), (74, true, 610), (75, true, 320), (76, true, 70), (78, false, 540), (79, false, 540), (81, false, 250), (82, true, 1680), (83, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse41_subset r hr

