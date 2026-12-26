import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse82

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf82 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse82)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (9, true, 10), (10, true, 10), (11, true, 24), (12, true, 24), (13, true, 24), (14, true, 10), (15, true, 4), (16, true, 6), (17, true, 10), (18, true, 10), (19, true, 8), (20, true, 4), (21, true, 22), (22, true, 24), (23, true, 294), (24, true, 270), (25, true, 24), (26, true, 24), (27, true, 96), (28, true, 10), (29, true, 24), (30, true, 24), (31, true, 24), (32, true, 72), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 34), (38, true, 24), (39, true, 24), (40, true, 24), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 34), (46, true, 24), (47, true, 24), (48, true, 10), (49, true, 48), (50, true, 24), (51, true, 48), (52, true, 24), (53, true, 10), (54, true, 10), (55, true, 34), (56, true, 10), (57, true, 10), (58, true, 34), (59, true, 24), (60, true, 10), (61, true, 34), (62, true, 5), (63, true, 7), (64, true, 24), (65, true, 24), (66, true, 294), (67, true, 24), (68, true, 24), (70, true, 318), (71, false, 270), (72, true, 48), (73, false, 48), (74, true, 96), (76, false, 10), (77, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse82_subset r hr

