import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse80

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf80 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse80)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 28), (3, true, 28), (4, true, 24), (5, true, 4), (6, true, 28), (7, true, 28), (8, true, 16), (9, true, 12), (10, true, 4), (11, true, 8), (12, true, 8), (13, true, 14), (14, true, 28), (15, true, 28), (16, true, 28), (17, true, 4), (18, true, 12), (19, true, 28), (20, true, 28), (21, true, 16), (22, true, 16), (23, true, 28), (24, true, 28), (25, true, 14), (26, true, 28), (27, true, 14), (28, true, 28), (29, true, 28), (30, true, 16), (31, true, 16), (32, true, 16), (33, true, 14), (34, true, 24), (35, true, 8), (36, true, 12), (37, true, 28), (38, true, 12), (39, true, 4), (40, true, 4), (41, true, 12), (42, true, 20), (43, true, 12), (44, true, 4), (45, true, 14), (46, true, 14), (47, true, 14), (48, true, 14), (49, true, 2), (50, true, 5), (51, true, 7), (52, true, 28), (53, true, 28), (54, true, 28), (55, true, 28), (56, true, 28), (58, true, 56), (59, true, 28), (61, true, 28), (62, true, 56), (63, true, 42), (64, true, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse80_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

