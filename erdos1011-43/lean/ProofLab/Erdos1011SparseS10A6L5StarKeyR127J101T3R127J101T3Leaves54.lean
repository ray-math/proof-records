import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse54

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse54)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 6), (11, true, 4), (12, true, 10), (13, true, 7), (14, true, 7), (15, true, 7), (16, true, 6), (17, true, 4), (18, true, 6), (19, true, 4), (20, true, 8), (21, true, 2), (22, true, 10), (23, true, 14), (24, true, 10), (25, true, 46), (26, true, 14), (27, true, 14), (28, true, 60), (29, true, 262), (30, true, 10), (31, true, 7), (32, true, 7), (33, true, 7), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 24), (39, true, 7), (40, true, 7), (41, true, 7), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 24), (47, true, 14), (48, true, 7), (49, true, 10), (50, true, 7), (51, true, 7), (52, true, 7), (53, true, 7), (54, true, 14), (55, true, 10), (56, true, 10), (57, true, 4), (58, true, 20), (59, true, 10), (60, true, 10), (61, true, 24), (62, true, 10), (63, true, 24), (64, true, 24), (65, true, 5), (66, true, 2), (67, true, 14), (68, true, 14), (69, true, 60), (70, true, 14), (71, true, 14), (72, false, 46), (74, true, 88), (76, false, 262)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse54_subset r hr

