import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse28

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse28)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 21), (5, true, 35), (6, true, 14), (7, true, 35), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 28), (13, true, 10), (14, true, 6), (15, true, 4), (16, true, 14), (17, true, 14), (18, true, 7), (19, true, 7), (20, true, 4), (21, true, 6), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 4), (26, true, 8), (27, true, 4), (28, true, 8), (29, true, 392), (30, true, 108), (31, true, 188), (32, true, 82), (33, true, 10), (34, true, 14), (35, true, 14), (36, true, 14), (37, true, 14), (38, true, 35), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 24), (44, true, 14), (45, true, 14), (46, true, 7), (47, true, 7), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 24), (53, true, 7), (54, true, 21), (55, true, 10), (56, true, 21), (57, true, 7), (58, true, 21), (59, true, 28), (60, true, 14), (61, true, 10), (62, true, 10), (63, true, 24), (64, true, 10), (65, true, 10), (66, true, 24), (67, true, 10), (68, true, 24), (69, true, 24), (70, true, 5), (71, true, 2), (72, true, 108), (73, true, 14), (74, true, 202), (75, true, 96), (76, true, 14), (77, true, 392), (78, false, 108), (79, false, 188), (81, false, 82), (82, true, 49), (83, false, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse28_subset r hr

