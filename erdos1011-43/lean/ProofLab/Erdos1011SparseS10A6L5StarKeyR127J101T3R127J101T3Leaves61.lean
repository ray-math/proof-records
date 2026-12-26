import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse61

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf61 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse61)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 1), (7, true, 3), (8, true, 5), (9, true, 30), (10, true, 1), (11, true, 5), (12, true, 5), (13, true, 1), (14, true, 5), (15, true, 4), (16, true, 2), (17, true, 5), (18, true, 1), (19, true, 6), (20, true, 5), (21, true, 5), (22, true, 31), (23, true, 35), (24, true, 60), (25, true, 25), (26, true, 30), (27, true, 4), (28, true, 2), (29, true, 6), (30, true, 6), (31, true, 26), (32, true, 6), (33, true, 3), (34, true, 3), (35, true, 6), (36, true, 4), (37, true, 2), (38, true, 4), (39, true, 2), (40, true, 12), (41, true, 12), (42, true, 6), (43, true, 12), (44, true, 1), (45, true, 4), (46, true, 1), (47, true, 4), (48, true, 2), (49, true, 5), (50, true, 1), (51, true, 6), (52, true, 6), (53, true, 3), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (60, false, 26), (61, true, 41), (62, true, 35), (63, true, 60), (64, false, 25), (65, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse61_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

