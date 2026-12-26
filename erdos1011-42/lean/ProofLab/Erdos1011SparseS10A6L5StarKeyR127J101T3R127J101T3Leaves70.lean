import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse70

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf70 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse70)
    (cert := [(0, true, 22), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 4), (20, true, 62), (21, true, 22), (22, true, 20), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 1), (27, true, 40), (28, true, 1), (29, true, 1), (30, true, 2), (31, true, 42), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 4), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 4), (45, true, 1), (46, true, 2), (47, true, 2), (48, true, 1), (49, true, 2), (50, true, 1), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 4), (55, true, 2), (56, true, 2), (57, true, 4), (58, true, 2), (59, true, 4), (60, true, 4), (61, true, 1), (62, true, 22), (63, true, 20), (64, true, 2), (65, true, 2), (66, true, 84), (68, true, 44), (69, false, 20), (73, true, 2), (74, true, 2), (75, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse70_subset r hr

