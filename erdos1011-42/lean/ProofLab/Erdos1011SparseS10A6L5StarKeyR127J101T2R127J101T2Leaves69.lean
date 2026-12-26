import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse69

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse69)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 90), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 5), (11, true, 5), (12, true, 2), (13, true, 18), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 390), (27, true, 160), (28, true, 80), (29, true, 80), (30, true, 60), (31, true, 5), (32, true, 2), (33, true, 18), (34, true, 20), (35, true, 20), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 25), (41, true, 16), (42, true, 4), (43, true, 20), (44, true, 20), (45, true, 5), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 25), (50, true, 8), (51, true, 16), (52, true, 14), (53, true, 18), (54, true, 5), (55, true, 40), (56, true, 10), (57, true, 10), (58, true, 40), (59, true, 10), (60, true, 10), (61, true, 5), (62, true, 5), (63, true, 25), (64, true, 5), (65, true, 5), (66, true, 25), (67, true, 5), (68, true, 25), (69, true, 25), (70, true, 5), (71, true, 5), (72, true, 10), (73, true, 170), (74, true, 70), (76, true, 400), (77, false, 160), (78, false, 80), (79, false, 60), (80, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse69_subset r hr

