import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse79

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf79 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse79)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 6), (5, true, 8), (6, true, 14), (7, true, 14), (8, true, 11), (9, true, 3), (10, true, 8), (11, true, 11), (12, true, 14), (13, true, 14), (14, true, 42), (15, true, 14), (16, true, 8), (17, true, 3), (18, true, 14), (19, true, 14), (20, true, 11), (21, true, 11), (22, true, 14), (23, true, 14), (24, true, 14), (25, true, 14), (26, true, 28), (27, true, 11), (28, true, 9), (29, true, 2), (30, true, 11), (31, true, 14), (32, true, 1), (33, true, 24), (34, true, 14), (35, true, 5), (36, true, 6), (37, true, 5), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 16), (43, true, 8), (44, true, 14), (45, true, 14), (46, true, 14), (47, true, 14), (48, true, 4), (49, true, 3), (50, true, 14), (51, true, 14), (52, true, 14), (53, true, 14), (54, true, 14), (56, true, 28), (57, true, 42), (59, true, 14), (60, true, 28), (61, true, 14), (62, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse79_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

