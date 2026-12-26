import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse62

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf62 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse62)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 4), (17, true, 38), (18, true, 14), (19, true, 2), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 4), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 12), (34, true, 4), (35, true, 2), (36, true, 1), (37, true, 2), (38, true, 2), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 2), (44, true, 4), (45, true, 2), (46, true, 4), (47, true, 2), (48, true, 14), (49, true, 14), (50, true, 2), (51, true, 14), (52, true, 52), (53, true, 2), (54, true, 2), (55, true, 14), (56, true, 4), (57, true, 4), (58, true, 1), (59, true, 38), (60, true, 14), (61, true, 14), (62, true, 14), (63, true, 2), (65, false, 38), (66, true, 14), (68, false, 2), (69, false, 14), (70, false, 2), (71, false, 2), (72, true, 114)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse62_subset r hr

