import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse91

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf91 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse91)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 6), (4, true, 14), (5, true, 8), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 5), (11, true, 6), (12, true, 11), (13, true, 11), (14, true, 14), (15, true, 56), (16, true, 14), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 14), (22, true, 42), (23, true, 9), (24, true, 2), (25, true, 11), (26, true, 3), (27, true, 8), (28, true, 14), (29, true, 8), (30, true, 3), (31, true, 11), (32, true, 11), (33, true, 14), (34, true, 25), (35, true, 3), (36, true, 9), (37, true, 13), (38, true, 5), (39, true, 3), (40, true, 3), (41, true, 14), (42, true, 8), (43, true, 8), (44, true, 14), (45, true, 14), (46, true, 14), (47, true, 14), (48, true, 4), (49, true, 3), (50, true, 14), (51, true, 14), (52, true, 14), (53, true, 14), (55, true, 14), (56, true, 84), (57, true, 14), (59, false, 42), (61, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse91_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

