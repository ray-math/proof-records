import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse31

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse31)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 50), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 6), (12, true, 6), (13, true, 7), (14, true, 7), (15, true, 7), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 2), (21, true, 8), (22, true, 8), (23, true, 2), (24, true, 210), (25, true, 6), (26, true, 7), (27, true, 7), (28, true, 7), (29, true, 14), (30, true, 14), (31, true, 7), (32, true, 7), (33, true, 50), (34, true, 36), (35, true, 4), (36, true, 2), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 20), (41, true, 7), (42, true, 7), (43, true, 7), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 20), (49, true, 7), (50, true, 14), (51, true, 6), (52, true, 14), (53, true, 7), (54, true, 7), (55, true, 14), (56, true, 4), (57, true, 2), (58, true, 6), (59, true, 20), (60, true, 6), (61, true, 6), (62, true, 20), (63, true, 6), (64, true, 20), (65, true, 20), (66, true, 3), (67, true, 4), (68, true, 14), (69, true, 14), (70, true, 14), (71, true, 14), (78, false, 210), (79, true, 92), (80, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse31_subset r hr

