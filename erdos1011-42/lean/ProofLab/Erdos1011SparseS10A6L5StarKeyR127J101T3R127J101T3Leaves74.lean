import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse74

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf74 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse74)
    (cert := [(0, true, 250), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 8), (10, true, 8), (11, true, 13), (12, true, 13), (13, true, 13), (14, true, 8), (15, true, 8), (16, true, 6), (17, true, 2), (18, true, 8), (19, true, 12), (20, true, 4), (21, true, 18), (22, true, 250), (23, true, 224), (24, true, 8), (25, true, 13), (26, true, 13), (27, true, 13), (28, true, 26), (29, true, 26), (30, true, 13), (31, true, 13), (32, true, 26), (33, true, 250), (34, true, 26), (35, true, 8), (36, true, 8), (37, true, 8), (38, true, 8), (39, true, 34), (40, true, 13), (41, true, 13), (42, true, 13), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 6), (47, true, 2), (48, true, 34), (49, true, 26), (50, true, 13), (51, true, 8), (52, true, 13), (53, true, 26), (54, true, 26), (55, true, 13), (56, true, 8), (57, true, 8), (58, true, 34), (59, true, 8), (60, true, 8), (61, true, 34), (62, true, 8), (63, true, 34), (64, true, 18), (65, true, 16), (66, true, 4), (67, true, 9), (68, true, 250), (69, true, 26), (70, true, 224), (71, true, 26), (72, true, 250), (74, true, 302), (75, false, 224), (76, true, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse74_subset r hr

