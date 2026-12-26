import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse63

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf63 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse63)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 16), (8, true, 16), (9, true, 21), (10, true, 21), (11, true, 21), (12, true, 16), (13, true, 6), (14, true, 10), (15, true, 16), (16, true, 8), (17, true, 8), (18, true, 16), (19, true, 21), (20, true, 21), (21, true, 21), (22, true, 10), (23, true, 6), (24, true, 16), (25, true, 16), (26, true, 16), (27, true, 21), (28, true, 21), (29, true, 21), (30, true, 16), (31, true, 16), (32, true, 16), (33, true, 6), (34, true, 10), (35, true, 42), (36, true, 21), (37, true, 16), (38, true, 42), (39, true, 21), (40, true, 21), (41, true, 42), (42, true, 16), (43, true, 12), (44, true, 4), (45, true, 16), (46, true, 16), (47, true, 4), (48, true, 2), (49, true, 10), (50, true, 16), (51, true, 5), (52, true, 42), (53, true, 42), (54, true, 42), (55, true, 42), (56, true, 42), (58, true, 42), (61, true, 42), (63, true, 42), (64, true, 42), (65, true, 42), (66, true, 42), (67, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse63_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

