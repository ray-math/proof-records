import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse76

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse76)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 4), (18, true, 38), (19, true, 56), (20, true, 2), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 2), (25, true, 2), (26, true, 16), (27, true, 2), (28, true, 4), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 4), (36, true, 1), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 1), (41, true, 1), (42, true, 2), (43, true, 18), (44, true, 2), (45, true, 18), (46, true, 18), (47, true, 2), (48, true, 18), (49, true, 2), (50, true, 18), (51, true, 2), (52, true, 2), (53, true, 4), (54, true, 2), (55, true, 2), (56, true, 4), (57, true, 2), (58, true, 4), (59, true, 4), (60, true, 1), (61, true, 16), (62, true, 18), (63, true, 2), (64, true, 38), (65, true, 18), (68, false, 38), (70, true, 56), (71, false, 18), (72, false, 2), (73, true, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse76_subset r hr

