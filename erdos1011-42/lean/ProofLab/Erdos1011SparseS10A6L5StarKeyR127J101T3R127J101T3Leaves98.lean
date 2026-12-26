import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse98

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf98 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse98)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 2), (6, true, 1), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 2), (14, true, 2), (15, true, 12), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 12), (22, true, 1), (23, true, 10), (24, true, 1), (25, true, 1), (26, true, 2), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 2), (31, true, 1), (32, true, 2), (33, true, 1), (34, true, 2), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 1), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 4), (50, true, 16), (51, true, 2), (53, true, 14), (54, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse98_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

