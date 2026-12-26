import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse81

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf81 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse81)
    (cert := [(0, true, 80), (1, true, 80), (2, true, 80), (3, true, 80), (4, true, 80), (5, true, 80), (6, true, 80), (7, true, 80), (8, true, 80), (9, true, 80), (10, true, 20), (11, true, 30), (12, true, 30), (13, true, 20), (14, true, 32), (15, true, 16), (16, true, 48), (17, true, 48), (18, true, 30), (19, true, 20), (20, true, 50), (21, true, 50), (22, true, 50), (23, true, 10), (24, true, 80), (25, true, 40), (26, true, 80), (27, true, 1640), (28, true, 1100), (29, true, 80), (30, true, 80), (31, true, 460), (32, true, 50), (33, true, 32), (34, true, 16), (35, true, 48), (36, true, 50), (37, true, 50), (38, true, 50), (39, true, 50), (40, true, 130), (41, true, 48), (42, true, 48), (43, true, 48), (44, true, 50), (45, true, 50), (46, true, 50), (47, true, 50), (48, true, 130), (49, true, 48), (50, true, 64), (51, true, 16), (52, true, 50), (53, true, 32), (54, true, 32), (55, true, 64), (56, true, 16), (57, true, 16), (58, true, 32), (59, true, 80), (60, true, 16), (61, true, 50), (62, true, 50), (63, true, 130), (64, true, 50), (65, true, 50), (66, true, 130), (67, true, 50), (68, true, 130), (69, true, 130), (70, true, 8), (71, true, 17), (72, true, 15), (73, true, 80), (74, true, 80), (75, true, 1180), (76, true, 540), (78, true, 1720), (79, false, 1100), (80, true, 160), (81, false, 48), (82, false, 460)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse81_subset r hr

