import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse33

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse33)
    (cert := [(0, true, 35), (1, true, 35), (2, true, 35), (3, true, 35), (4, true, 35), (5, true, 35), (6, true, 315), (7, true, 35), (8, true, 35), (9, true, 35), (10, true, 20), (11, true, 15), (12, true, 5), (13, true, 7), (14, true, 63), (15, true, 35), (16, true, 35), (17, true, 35), (18, true, 35), (19, true, 15), (20, true, 5), (21, true, 20), (22, true, 20), (23, true, 20), (24, true, 35), (25, true, 15), (26, true, 15), (27, true, 25), (28, true, 1400), (29, true, 5), (30, true, 135), (31, true, 280), (32, true, 280), (33, true, 665), (34, true, 20), (35, true, 56), (36, true, 14), (37, true, 70), (38, true, 70), (39, true, 20), (40, true, 20), (41, true, 20), (42, true, 20), (43, true, 90), (44, true, 7), (45, true, 63), (46, true, 70), (47, true, 70), (48, true, 20), (49, true, 20), (50, true, 20), (51, true, 20), (52, true, 90), (53, true, 28), (54, true, 63), (55, true, 42), (56, true, 63), (57, true, 20), (58, true, 140), (59, true, 35), (60, true, 35), (61, true, 140), (62, true, 35), (63, true, 35), (64, true, 20), (65, true, 20), (66, true, 90), (67, true, 20), (68, true, 20), (69, true, 90), (70, true, 20), (71, true, 90), (72, true, 90), (73, true, 10), (74, true, 25), (75, true, 5), (76, true, 35), (77, true, 170), (78, true, 700), (84, false, 5), (85, true, 1400), (86, false, 135), (87, false, 280), (88, false, 665), (89, false, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse33_subset r hr

