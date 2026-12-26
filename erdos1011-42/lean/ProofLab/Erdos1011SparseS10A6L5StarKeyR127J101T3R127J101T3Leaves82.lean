import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse82

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf82 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse82)
    (cert := [(0, true, 408), (1, true, 48), (2, true, 48), (3, true, 48), (4, true, 48), (5, true, 48), (6, true, 48), (7, true, 48), (8, true, 44), (9, true, 48), (10, true, 8), (11, true, 8), (12, true, 27), (13, true, 27), (14, true, 27), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 40), (20, true, 16), (21, true, 408), (22, true, 408), (23, true, 360), (24, true, 48), (25, true, 48), (26, true, 48), (27, true, 8), (28, true, 27), (29, true, 27), (30, true, 21), (31, true, 6), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 8), (36, true, 56), (37, true, 27), (38, true, 27), (39, true, 27), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 56), (45, true, 18), (46, true, 21), (47, true, 21), (48, true, 15), (49, true, 8), (50, true, 21), (51, true, 21), (52, true, 33), (53, true, 6), (54, true, 48), (55, true, 18), (56, true, 9), (57, true, 3), (58, true, 3), (59, true, 8), (60, true, 8), (61, true, 56), (62, true, 8), (63, true, 8), (64, true, 56), (65, true, 4), (66, true, 4), (67, true, 56), (68, true, 16), (69, true, 40), (70, true, 3), (71, true, 8), (72, true, 13), (73, true, 408), (74, true, 408), (75, true, 48), (76, true, 48), (77, true, 816), (78, true, 96), (79, false, 360), (80, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse82_subset r hr

