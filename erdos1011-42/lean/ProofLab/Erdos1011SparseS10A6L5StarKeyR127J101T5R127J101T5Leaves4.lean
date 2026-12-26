import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T5R127J101T5Sparse4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse4)
    (cert := [(0, true, 64), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 4), (8, true, 18), (9, true, 16), (10, true, 2), (11, true, 7), (12, true, 4), (13, true, 7), (14, true, 4), (15, true, 4), (16, true, 7), (17, true, 14), (18, true, 8), (19, true, 64), (20, true, 64), (21, true, 46), (25, true, 18), (26, true, 18), (27, true, 3), (28, true, 8), (29, true, 11), (30, true, 11), (31, true, 20), (32, true, 2), (33, true, 11), (34, true, 11), (35, true, 11), (37, true, 22), (39, true, 18), (40, true, 15), (41, true, 7), (42, true, 8), (43, true, 18), (45, true, 3), (46, true, 18), (47, true, 10), (48, true, 2), (50, true, 10), (51, true, 12), (52, true, 18), (53, true, 4), (54, true, 22), (56, true, 6), (58, true, 16), (60, true, 11), (61, true, 64), (62, true, 18), (63, true, 64), (64, true, 18), (65, true, 128), (66, true, 36), (67, false, 46)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse4)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (10, true, 8), (11, true, 3), (12, true, 2), (13, true, 3), (14, true, 2), (15, true, 1), (16, true, 4), (17, true, 8), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 3), (28, true, 2), (29, true, 5), (30, true, 5), (32, true, 8), (33, true, 5), (34, true, 5), (35, true, 4), (36, true, 1), (38, true, 8), (39, true, 8), (40, true, 5), (41, true, 3), (42, true, 3), (43, true, 7), (44, true, 2), (46, true, 8), (47, true, 2), (48, true, 3), (49, true, 2), (50, true, 8), (52, true, 8), (55, true, 8), (57, true, 8), (59, true, 1), (60, true, 3), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 8), (66, true, 16), (67, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

