import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse86

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf86 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse86)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 2), (9, true, 2), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 6), (18, true, 8), (19, true, 12), (20, true, 12), (21, true, 12), (22, true, 102), (23, true, 90), (24, true, 12), (25, true, 12), (26, true, 2), (27, true, 6), (28, true, 6), (29, true, 3), (30, true, 2), (31, true, 12), (32, true, 15), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 14), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 14), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 2), (49, true, 12), (50, true, 6), (51, true, 9), (52, true, 9), (53, true, 2), (54, true, 2), (55, true, 14), (56, true, 2), (57, true, 2), (58, true, 14), (59, true, 6), (60, true, 8), (61, true, 14), (62, true, 1), (63, true, 5), (64, true, 12), (65, true, 12), (66, true, 102), (67, true, 12), (68, true, 12), (70, true, 114), (71, false, 90), (72, true, 12), (73, false, 9), (74, true, 12), (75, true, 24), (76, false, 2), (77, true, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse86_subset r hr

