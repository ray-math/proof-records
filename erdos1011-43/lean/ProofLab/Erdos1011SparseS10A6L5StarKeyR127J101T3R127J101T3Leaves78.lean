import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse78

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf78 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse78)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 1), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 1), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 14), (20, true, 2), (21, true, 1), (22, true, 2), (23, true, 14), (24, true, 1), (25, true, 1), (26, true, 2), (27, true, 12), (28, true, 2), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 2), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 2), (41, true, 1), (42, true, 1), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 1), (47, true, 2), (48, true, 2), (49, true, 2), (52, true, 2), (53, true, 6), (54, true, 14), (55, true, 2), (56, true, 16), (57, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse78_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

