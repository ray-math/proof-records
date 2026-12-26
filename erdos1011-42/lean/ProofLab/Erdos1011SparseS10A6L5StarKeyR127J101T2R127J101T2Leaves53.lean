import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse53

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse53)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 84), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 6), (10, true, 6), (11, true, 4), (12, true, 20), (13, true, 8), (14, true, 16), (15, true, 12), (16, true, 12), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 12), (25, true, 138), (26, true, 126), (27, true, 150), (28, true, 294), (29, true, 72), (30, true, 84), (31, true, 6), (32, true, 8), (33, true, 16), (34, true, 24), (35, true, 24), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 30), (41, true, 4), (42, true, 20), (43, true, 4), (44, true, 20), (45, true, 24), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 30), (51, true, 8), (52, true, 20), (53, true, 20), (54, true, 6), (55, true, 48), (56, true, 8), (57, true, 20), (58, true, 12), (59, true, 48), (60, true, 6), (61, true, 6), (62, true, 30), (63, true, 6), (64, true, 6), (65, true, 30), (66, true, 6), (67, true, 30), (68, true, 30), (69, true, 3), (70, true, 9), (71, true, 138), (72, true, 150), (73, true, 12), (74, true, 12), (75, true, 12), (77, false, 126), (78, true, 444), (79, false, 138), (80, false, 24), (81, false, 84), (82, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse53_subset r hr

