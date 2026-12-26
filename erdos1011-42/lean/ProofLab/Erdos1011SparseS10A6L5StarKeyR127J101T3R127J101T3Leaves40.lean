import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse40

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse40)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 45), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 9), (11, true, 1), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 40), (19, true, 40), (20, true, 5), (21, true, 50), (22, true, 45), (23, true, 85), (24, true, 9), (25, true, 1), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 8), (30, true, 2), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 4), (35, true, 8), (36, true, 9), (37, true, 7), (38, true, 20), (39, true, 5), (40, true, 5), (41, true, 20), (42, true, 5), (43, true, 5), (44, true, 10), (45, true, 10), (46, true, 5), (47, true, 5), (48, true, 10), (49, true, 5), (50, true, 5), (51, true, 50), (52, true, 5), (55, false, 40), (56, false, 40), (58, true, 55), (59, false, 45), (61, true, 85)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse40_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

