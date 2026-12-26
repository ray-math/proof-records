import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse83

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf83 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse83)
    (cert := [(0, true, 40), (1, true, 40), (2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 10), (8, true, 10), (9, true, 24), (10, true, 16), (11, true, 8), (12, true, 24), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 30), (18, true, 20), (19, true, 40), (20, true, 350), (21, true, 310), (22, true, 40), (23, true, 40), (24, true, 40), (25, true, 10), (26, true, 8), (27, true, 16), (28, true, 24), (29, true, 40), (30, true, 40), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 50), (36, true, 24), (37, true, 24), (38, true, 24), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 50), (44, true, 32), (45, true, 8), (46, true, 8), (47, true, 16), (48, true, 10), (49, true, 40), (50, true, 24), (51, true, 8), (52, true, 40), (53, true, 16), (54, true, 8), (55, true, 8), (56, true, 10), (57, true, 10), (58, true, 50), (59, true, 10), (60, true, 10), (61, true, 50), (62, true, 10), (63, true, 40), (64, true, 50), (65, true, 4), (66, true, 1), (67, true, 15), (68, true, 40), (69, true, 40), (70, true, 350), (71, true, 40), (72, true, 40), (74, true, 390), (75, false, 310), (76, true, 80), (77, false, 24), (78, true, 40), (80, false, 10), (81, true, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse83_subset r hr

