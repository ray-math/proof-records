import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse44

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse44)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 26), (7, true, 1), (8, true, 5), (9, true, 5), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 5), (14, true, 5), (15, true, 1), (16, true, 5), (17, true, 1), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 1), (23, true, 3), (24, true, 1), (25, true, 3), (26, true, 21), (27, true, 21), (28, true, 47), (29, true, 19), (30, true, 5), (31, true, 47), (32, true, 71), (33, true, 2), (34, true, 4), (35, true, 2), (36, true, 6), (37, true, 6), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 8), (43, true, 3), (44, true, 3), (45, true, 6), (46, true, 4), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 8), (53, true, 5), (54, true, 5), (55, true, 2), (56, true, 2), (57, true, 12), (58, true, 4), (59, true, 2), (60, true, 12), (61, true, 6), (62, true, 2), (63, true, 2), (64, true, 8), (65, true, 2), (66, true, 2), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 2), (71, true, 1), (72, true, 52), (73, true, 5), (74, true, 24), (75, true, 5), (77, false, 47), (78, false, 19), (79, true, 5), (80, true, 118), (81, false, 2), (82, false, 21), (83, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse44_subset r hr

