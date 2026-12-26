import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse20

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse20)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 35), (4, true, 21), (5, true, 14), (6, true, 14), (7, true, 35), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 10), (12, true, 6), (13, true, 4), (14, true, 14), (15, true, 14), (16, true, 14), (17, true, 4), (18, true, 6), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 4), (23, true, 8), (24, true, 8), (25, true, 4), (26, true, 102), (27, true, 116), (28, true, 234), (29, true, 10), (30, true, 14), (31, true, 14), (32, true, 14), (33, true, 14), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 24), (39, true, 14), (40, true, 14), (41, true, 14), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 24), (47, true, 35), (48, true, 21), (49, true, 21), (50, true, 21), (51, true, 7), (52, true, 4), (53, true, 6), (54, true, 7), (55, true, 21), (56, true, 21), (57, true, 14), (58, true, 14), (59, true, 14), (60, true, 10), (61, true, 10), (62, true, 24), (63, true, 10), (64, true, 10), (65, true, 24), (66, true, 10), (67, true, 24), (68, true, 24), (69, true, 3), (70, true, 4), (71, true, 14), (72, true, 116), (73, true, 14), (74, true, 14), (75, false, 234), (76, true, 77), (77, true, 14), (79, true, 116), (81, false, 102), (82, false, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse20_subset r hr

