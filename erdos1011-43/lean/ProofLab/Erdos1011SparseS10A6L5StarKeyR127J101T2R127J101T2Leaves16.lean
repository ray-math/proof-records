import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse16

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse16)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (10, true, 8), (11, true, 8), (12, true, 26), (13, true, 26), (14, true, 26), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 4), (20, true, 18), (21, true, 10), (22, true, 2), (23, true, 250), (24, true, 8), (25, true, 26), (26, true, 26), (27, true, 156), (28, true, 26), (29, true, 26), (30, true, 26), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 34), (36, true, 26), (37, true, 130), (38, true, 26), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 34), (44, true, 26), (45, true, 78), (46, true, 26), (47, true, 26), (48, true, 8), (49, true, 52), (50, true, 26), (51, true, 52), (52, true, 26), (53, true, 8), (54, true, 8), (55, true, 6), (56, true, 26), (57, true, 2), (58, true, 8), (59, true, 8), (60, true, 34), (61, true, 8), (62, true, 34), (63, true, 34), (64, true, 4), (65, true, 9), (66, true, 26), (67, true, 26), (68, true, 26), (69, true, 26), (70, false, 250), (71, true, 104), (72, true, 52), (76, true, 156), (78, false, 156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse16_subset r hr

