import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse36

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse36)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 8), (12, true, 2), (13, true, 10), (14, true, 7), (15, true, 7), (16, true, 7), (17, true, 10), (18, true, 6), (19, true, 4), (20, true, 6), (21, true, 4), (22, true, 10), (23, true, 4), (24, true, 6), (25, true, 14), (26, true, 70), (27, true, 200), (28, true, 14), (29, true, 14), (30, true, 322), (31, true, 38), (32, true, 10), (33, true, 7), (34, true, 7), (35, true, 7), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 24), (41, true, 7), (42, true, 7), (43, true, 7), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (48, true, 24), (49, true, 7), (50, true, 14), (51, true, 10), (52, true, 7), (53, true, 14), (54, true, 14), (55, true, 7), (56, true, 10), (57, true, 10), (58, true, 24), (59, true, 10), (60, true, 10), (61, true, 24), (62, true, 10), (63, true, 24), (64, true, 24), (65, true, 3), (66, true, 4), (67, true, 14), (68, true, 84), (69, true, 214), (70, true, 52), (76, false, 70), (78, false, 200), (79, true, 350), (80, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse36_subset r hr

