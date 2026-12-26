import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse83

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf83 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse83)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (10, true, 8), (11, true, 8), (12, true, 13), (13, true, 13), (14, true, 13), (15, true, 2), (16, true, 6), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 10), (21, true, 4), (22, true, 2), (23, true, 18), (24, true, 26), (25, true, 26), (26, true, 26), (27, true, 26), (28, true, 26), (29, true, 328), (30, true, 8), (31, true, 13), (32, true, 13), (33, true, 13), (34, true, 8), (35, true, 8), (36, true, 8), (37, true, 8), (38, true, 34), (39, true, 13), (40, true, 13), (41, true, 13), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 34), (47, true, 13), (48, true, 13), (49, true, 13), (50, true, 8), (51, true, 13), (52, true, 26), (53, true, 26), (54, true, 13), (55, true, 8), (56, true, 8), (57, true, 26), (58, true, 8), (59, true, 8), (60, true, 8), (61, true, 34), (62, true, 8), (63, true, 34), (64, true, 34), (65, true, 8), (66, true, 5), (67, true, 26), (68, true, 26), (69, true, 26), (70, true, 26), (71, true, 26), (73, true, 52), (74, true, 78), (75, false, 328)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse83_subset r hr

