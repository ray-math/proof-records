import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse57

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf57 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse57)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (10, true, 10), (11, true, 10), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 2), (16, true, 8), (17, true, 10), (18, true, 6), (19, true, 4), (20, true, 6), (21, true, 4), (22, true, 4), (23, true, 16), (24, true, 6), (25, true, 82), (26, true, 214), (27, true, 98), (28, true, 230), (29, true, 10), (30, true, 8), (31, true, 8), (32, true, 8), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 26), (38, true, 8), (39, true, 8), (40, true, 8), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 26), (46, true, 8), (47, true, 16), (48, true, 10), (49, true, 8), (50, true, 16), (51, true, 16), (52, true, 8), (53, true, 16), (54, true, 16), (55, true, 16), (56, true, 8), (57, true, 8), (58, true, 10), (59, true, 10), (60, true, 26), (61, true, 10), (62, true, 10), (63, true, 26), (64, true, 10), (65, true, 26), (66, true, 26), (67, true, 5), (68, true, 3), (69, true, 16), (70, true, 230), (71, true, 82), (72, true, 16), (74, false, 214), (75, true, 328), (76, false, 82), (77, true, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse57_subset r hr

