import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse112

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf112 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse112)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 2), (10, true, 2), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 14), (19, true, 10), (20, true, 12), (21, true, 90), (22, true, 12), (23, true, 2), (24, true, 90), (25, true, 78), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 12), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 14), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 6), (43, true, 8), (44, true, 6), (45, true, 12), (46, true, 2), (47, true, 12), (48, true, 6), (49, true, 12), (50, true, 6), (51, true, 12), (52, true, 12), (53, true, 12), (54, true, 2), (55, true, 2), (56, true, 14), (57, true, 2), (58, true, 2), (59, true, 14), (60, true, 2), (61, true, 14), (62, true, 6), (63, true, 8), (64, true, 1), (65, true, 5), (66, true, 12), (67, true, 12), (68, true, 12), (70, true, 102), (72, true, 22), (73, true, 90), (74, false, 78), (75, true, 12), (76, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse112_subset r hr

