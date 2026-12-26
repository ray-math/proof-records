import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse53

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse53)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 11), (10, true, 2), (11, true, 2), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 10), (20, true, 4), (21, true, 90), (22, true, 12), (23, true, 102), (24, true, 12), (25, true, 12), (26, true, 12), (27, true, 12), (28, true, 2), (29, true, 6), (30, true, 6), (31, true, 6), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 14), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 14), (45, true, 6), (46, true, 12), (47, true, 2), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 6), (54, true, 2), (55, true, 2), (56, true, 14), (57, true, 2), (58, true, 2), (59, true, 14), (60, true, 1), (61, true, 1), (62, true, 6), (63, true, 8), (64, true, 14), (65, true, 1), (66, true, 5), (67, true, 12), (68, true, 102), (69, true, 12), (70, true, 12), (71, false, 90), (74, true, 114), (75, true, 24), (76, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse53_subset r hr

