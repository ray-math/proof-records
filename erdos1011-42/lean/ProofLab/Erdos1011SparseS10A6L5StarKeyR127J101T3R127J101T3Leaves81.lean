import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse81

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf81 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse81)
    (cert := [(0, true, 33), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 5), (11, true, 5), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 3), (16, true, 1), (17, true, 1), (18, true, 5), (19, true, 5), (20, true, 2), (21, true, 3), (22, true, 8), (23, true, 2), (24, true, 3), (25, true, 33), (26, true, 33), (27, true, 25), (28, true, 8), (29, true, 8), (30, true, 139), (31, true, 5), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 13), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 5), (44, true, 5), (45, true, 5), (46, true, 5), (47, true, 13), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 5), (52, true, 4), (53, true, 8), (54, true, 8), (55, true, 4), (56, true, 5), (57, true, 5), (58, true, 13), (59, true, 5), (60, true, 5), (61, true, 13), (62, true, 5), (63, true, 13), (64, true, 13), (65, true, 1), (66, true, 3), (67, true, 33), (68, true, 8), (69, true, 33), (70, true, 8), (71, true, 8), (72, true, 66), (73, true, 16), (74, false, 25), (75, false, 139)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse81_subset r hr

