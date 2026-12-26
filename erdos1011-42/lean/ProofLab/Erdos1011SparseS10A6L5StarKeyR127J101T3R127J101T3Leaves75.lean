import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse75

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf75 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse75)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (10, true, 2), (11, true, 6), (12, true, 6), (13, true, 2), (14, true, 13), (15, true, 13), (16, true, 13), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 26), (22, true, 8), (23, true, 26), (24, true, 26), (25, true, 302), (26, true, 8), (27, true, 13), (28, true, 13), (29, true, 13), (30, true, 26), (31, true, 26), (32, true, 26), (33, true, 8), (34, true, 8), (35, true, 8), (36, true, 8), (37, true, 34), (38, true, 13), (39, true, 13), (40, true, 13), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 34), (46, true, 26), (47, true, 13), (48, true, 8), (49, true, 13), (50, true, 26), (51, true, 13), (52, true, 26), (53, true, 8), (54, true, 8), (55, true, 12), (56, true, 4), (57, true, 18), (58, true, 8), (59, true, 8), (60, true, 34), (61, true, 8), (62, true, 34), (63, true, 34), (64, true, 4), (65, true, 9), (66, true, 26), (67, true, 26), (68, true, 26), (69, true, 26), (72, true, 78), (73, true, 52), (74, false, 302)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse75_subset r hr

