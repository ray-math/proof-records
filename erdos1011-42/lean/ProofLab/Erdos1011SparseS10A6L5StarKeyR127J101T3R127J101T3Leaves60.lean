import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse60

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf60 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse60)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 10), (10, true, 254), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 6), (15, true, 4), (16, true, 12), (17, true, 10), (18, true, 12), (19, true, 2), (20, true, 8), (21, true, 2), (22, true, 8), (23, true, 12), (24, true, 12), (25, true, 12), (26, true, 254), (27, true, 372), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 242), (32, true, 22), (33, true, 6), (34, true, 12), (35, true, 4), (36, true, 2), (37, true, 12), (38, true, 8), (39, true, 10), (40, true, 12), (41, true, 4), (42, true, 18), (43, true, 44), (44, true, 44), (45, true, 22), (46, true, 44), (47, true, 12), (48, true, 10), (49, true, 10), (50, true, 12), (51, true, 22), (52, true, 22), (53, true, 22), (54, true, 11), (55, true, 12), (56, true, 12), (57, true, 12), (60, false, 242), (61, true, 278), (63, false, 372)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t3_sparse60_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

