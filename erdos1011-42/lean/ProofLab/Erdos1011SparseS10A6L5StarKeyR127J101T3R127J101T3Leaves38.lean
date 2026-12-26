import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse38

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse38)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 3), (14, true, 2), (15, true, 2), (16, true, 3), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 5), (21, true, 5), (22, true, 4), (23, true, 1), (24, true, 5), (25, true, 4), (26, true, 3), (27, true, 6), (28, true, 103), (29, true, 69), (30, true, 111), (31, true, 77), (32, true, 5), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 13), (41, true, 4), (42, true, 4), (43, true, 4), (44, true, 5), (45, true, 5), (46, true, 5), (47, true, 5), (48, true, 13), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 5), (53, true, 8), (54, true, 4), (55, true, 4), (56, true, 8), (57, true, 5), (58, true, 5), (59, true, 13), (60, true, 5), (61, true, 5), (62, true, 13), (63, true, 5), (64, true, 13), (65, true, 13), (66, true, 1), (67, true, 3), (68, true, 77), (69, true, 111), (70, true, 8), (71, false, 103), (76, false, 69), (78, true, 188)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse38_subset r hr

