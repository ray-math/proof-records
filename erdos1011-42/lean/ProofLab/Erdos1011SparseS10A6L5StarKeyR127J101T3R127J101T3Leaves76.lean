import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse76

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse76)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 2), (12, true, 2), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 14), (21, true, 114), (22, true, 12), (23, true, 12), (24, true, 10), (25, true, 2), (26, true, 102), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 12), (31, true, 114), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 14), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 12), (45, true, 2), (46, true, 6), (47, true, 12), (48, true, 2), (49, true, 6), (50, true, 12), (51, true, 6), (52, true, 12), (53, true, 2), (54, true, 2), (55, true, 14), (56, true, 2), (57, true, 2), (58, true, 14), (59, true, 2), (60, true, 14), (61, true, 8), (62, true, 2), (63, true, 4), (64, true, 1), (65, true, 5), (66, true, 12), (67, true, 12), (68, true, 12), (71, true, 126), (72, true, 138), (73, true, 10), (74, false, 102)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse76_subset r hr

