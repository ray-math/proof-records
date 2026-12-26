import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse52

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse52)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 6), (8, true, 6), (9, true, 7), (10, true, 7), (11, true, 7), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 2), (17, true, 2), (18, true, 14), (19, true, 2), (20, true, 30), (21, true, 146), (22, true, 14), (23, true, 6), (24, true, 7), (25, true, 7), (26, true, 7), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 20), (32, true, 7), (33, true, 7), (34, true, 7), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 20), (40, true, 7), (41, true, 14), (42, true, 6), (43, true, 14), (44, true, 7), (45, true, 7), (46, true, 14), (47, true, 6), (48, true, 6), (49, true, 20), (50, true, 6), (51, true, 6), (52, true, 20), (53, true, 14), (54, true, 14), (55, true, 14), (56, true, 14), (57, true, 14), (58, true, 190), (59, true, 14), (60, true, 14), (61, true, 14), (62, true, 20), (63, true, 20), (64, true, 3), (65, true, 4), (66, true, 44), (67, true, 14), (68, true, 160), (69, true, 14), (71, false, 30), (72, false, 146), (73, true, 14), (75, true, 296)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse52_subset r hr

