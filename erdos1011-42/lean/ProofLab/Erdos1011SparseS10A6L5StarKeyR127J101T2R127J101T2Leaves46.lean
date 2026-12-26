import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse46

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse46)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 10), (3, true, 12), (4, true, 71), (5, true, 71), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 2), (13, true, 2), (14, true, 12), (15, true, 12), (16, true, 12), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 8), (22, true, 6), (23, true, 12), (24, true, 71), (25, true, 14), (26, true, 145), (27, true, 12), (28, true, 171), (29, true, 2), (30, true, 71), (31, true, 12), (32, true, 12), (33, true, 59), (34, true, 12), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 14), (40, true, 12), (41, true, 12), (42, true, 12), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 14), (48, true, 24), (49, true, 2), (50, true, 24), (51, true, 1), (52, true, 11), (53, true, 12), (54, true, 12), (55, true, 12), (56, true, 2), (57, true, 2), (58, true, 14), (59, true, 2), (60, true, 2), (61, true, 14), (62, true, 14), (63, true, 14), (64, true, 1), (65, true, 5), (66, true, 12), (67, true, 14), (68, true, 12), (69, true, 157), (70, true, 12), (72, false, 14), (73, false, 145), (75, true, 183), (76, false, 2), (78, true, 83), (79, true, 71), (80, false, 59)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse46_subset r hr

