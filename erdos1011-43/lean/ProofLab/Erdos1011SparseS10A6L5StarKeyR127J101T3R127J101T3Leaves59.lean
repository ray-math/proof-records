import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse59

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf59 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse59)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 60), (7, true, 8), (8, true, 10), (9, true, 8), (10, true, 8), (11, true, 6), (12, true, 8), (13, true, 6), (14, true, 4), (15, true, 8), (16, true, 8), (17, true, 2), (18, true, 8), (19, true, 8), (20, true, 2), (21, true, 18), (22, true, 8), (23, true, 8), (24, true, 210), (25, true, 52), (26, true, 52), (27, true, 18), (28, true, 18), (29, true, 18), (30, true, 98), (31, true, 18), (32, true, 2), (33, true, 8), (34, true, 8), (35, true, 18), (36, true, 18), (37, true, 8), (38, true, 8), (39, true, 2), (40, true, 36), (41, true, 6), (42, true, 30), (43, true, 18), (44, true, 14), (45, true, 22), (46, true, 8), (47, true, 10), (48, true, 18), (49, true, 8), (50, true, 8), (51, true, 2), (52, true, 18), (53, true, 18), (54, true, 9), (55, true, 8), (56, true, 8), (57, true, 8), (59, false, 52), (60, false, 98), (61, true, 226), (62, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse59_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

