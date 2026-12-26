import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse71

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf71 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse71)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 6), (4, true, 2), (5, true, 6), (6, true, 2), (7, true, 6), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 50), (23, true, 2), (24, true, 52), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 4), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 4), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 4), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 4), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 4), (51, true, 2), (52, true, 4), (53, true, 4), (54, true, 1), (55, true, 2), (56, true, 2), (57, true, 50), (58, true, 2), (60, true, 2), (61, false, 50), (63, true, 54), (64, false, 2), (65, false, 2), (66, false, 2), (67, false, 2), (68, false, 2), (69, false, 4), (70, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse71_subset r hr

