import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse37

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse37)
    (cert := [(0, true, 35), (1, true, 35), (2, true, 35), (3, true, 35), (4, true, 35), (5, true, 35), (6, true, 350), (7, true, 35), (8, true, 35), (9, true, 30), (10, true, 10), (11, true, 10), (12, true, 63), (13, true, 7), (14, true, 35), (15, true, 35), (16, true, 35), (17, true, 35), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 5), (23, true, 35), (24, true, 35), (25, true, 5), (26, true, 315), (27, true, 315), (28, true, 105), (29, true, 445), (30, true, 35), (31, true, 665), (32, true, 585), (33, true, 10), (34, true, 63), (35, true, 7), (36, true, 70), (37, true, 70), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 80), (43, true, 63), (44, true, 7), (45, true, 70), (46, true, 70), (47, true, 10), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 80), (52, true, 28), (53, true, 56), (54, true, 56), (55, true, 56), (56, true, 10), (57, true, 140), (58, true, 70), (59, true, 140), (60, true, 70), (61, true, 10), (62, true, 10), (63, true, 80), (64, true, 10), (65, true, 10), (66, true, 80), (67, true, 5), (68, true, 5), (69, true, 80), (70, true, 80), (71, true, 10), (72, true, 25), (73, true, 35), (74, true, 140), (75, true, 480), (76, true, 35), (79, false, 315), (80, false, 315), (82, false, 105), (84, false, 445), (85, true, 35), (86, true, 1250)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse37_subset r hr

