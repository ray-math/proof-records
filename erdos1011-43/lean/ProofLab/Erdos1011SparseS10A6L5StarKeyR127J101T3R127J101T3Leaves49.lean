import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse49

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse49)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 12), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 42), (8, true, 42), (9, true, 42), (10, true, 40), (11, true, 42), (12, true, 42), (13, true, 2), (14, true, 80), (15, true, 42), (16, true, 40), (17, true, 42), (18, true, 14), (19, true, 42), (20, true, 14), (21, true, 42), (22, true, 14), (23, true, 82), (24, true, 40), (25, true, 42), (26, true, 82), (27, true, 2), (28, true, 80), (29, true, 164), (30, true, 1354), (31, true, 42), (32, true, 1966), (33, true, 820), (34, true, 778), (35, true, 82), (36, true, 56), (37, true, 56), (38, true, 56), (39, true, 570), (40, true, 82), (41, true, 82), (42, true, 82), (43, true, 82), (44, true, 164), (45, true, 42), (46, true, 14), (47, true, 42), (48, true, 14), (49, true, 42), (50, true, 14), (51, true, 82), (52, true, 82), (53, true, 82), (54, true, 82), (55, true, 164), (56, true, 138), (57, true, 82), (58, true, 138), (59, true, 30), (60, true, 138), (61, true, 30), (62, true, 82), (63, true, 82), (64, true, 164), (65, true, 82), (66, true, 82), (67, true, 164), (68, true, 82), (69, true, 164), (70, true, 164), (71, true, 15), (72, true, 26), (73, true, 778), (74, true, 1396), (75, true, 42), (76, true, 42), (77, true, 30), (78, false, 1354), (81, true, 2008), (82, false, 778), (83, true, 820), (84, false, 570)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse49_subset r hr

