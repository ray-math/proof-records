import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse95

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf95 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse95)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 10), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 10), (12, true, 12), (13, true, 6), (14, true, 4), (15, true, 12), (16, true, 2), (17, true, 8), (18, true, 8), (19, true, 2), (20, true, 12), (21, true, 12), (22, true, 12), (23, true, 12), (24, true, 12), (25, true, 12), (26, true, 336), (27, true, 22), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 2), (32, true, 12), (33, true, 8), (34, true, 6), (35, true, 12), (36, true, 4), (37, true, 10), (38, true, 12), (39, true, 10), (40, true, 12), (41, true, 44), (42, true, 44), (43, true, 22), (44, true, 44), (45, true, 22), (46, true, 12), (47, true, 10), (48, true, 4), (49, true, 12), (50, true, 6), (51, true, 22), (52, true, 22), (53, true, 11), (54, true, 12), (55, true, 12), (56, true, 12), (57, true, 12), (59, true, 12), (60, true, 36), (61, true, 12), (65, false, 336)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse95_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

