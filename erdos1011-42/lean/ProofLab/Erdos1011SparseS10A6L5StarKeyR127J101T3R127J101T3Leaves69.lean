import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse69

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse69)
    (cert := [(0, true, 435), (1, true, 39), (2, true, 39), (3, true, 39), (4, true, 39), (5, true, 273), (6, true, 39), (7, true, 39), (8, true, 39), (9, true, 3), (10, true, 3), (11, true, 65), (12, true, 13), (13, true, 65), (14, true, 13), (15, true, 39), (16, true, 39), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 30), (22, true, 36), (23, true, 15), (24, true, 435), (25, true, 396), (26, true, 234), (27, true, 273), (28, true, 39), (29, true, 3), (30, true, 65), (31, true, 13), (32, true, 78), (33, true, 78), (34, true, 39), (35, true, 942), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 81), (41, true, 52), (42, true, 26), (43, true, 78), (44, true, 78), (45, true, 3), (46, true, 3), (47, true, 3), (48, true, 3), (49, true, 81), (50, true, 52), (51, true, 65), (52, true, 39), (53, true, 3), (54, true, 52), (55, true, 104), (56, true, 26), (57, true, 65), (58, true, 39), (59, true, 156), (60, true, 3), (61, true, 3), (62, true, 81), (63, true, 3), (64, true, 3), (65, true, 81), (66, true, 3), (67, true, 81), (68, true, 36), (69, true, 9), (70, true, 36), (71, true, 3), (72, true, 36), (73, true, 435), (74, true, 435), (75, true, 39), (76, true, 39), (77, true, 435), (78, false, 234), (79, true, 981), (80, false, 396), (83, false, 78), (84, true, 39), (85, false, 273)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse69_subset r hr

