import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse62

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf62 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse62)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 16), (8, true, 16), (9, true, 11), (10, true, 11), (11, true, 11), (12, true, 16), (13, true, 16), (14, true, 4), (15, true, 6), (16, true, 6), (17, true, 16), (18, true, 16), (19, true, 11), (20, true, 11), (21, true, 11), (22, true, 16), (23, true, 16), (24, true, 16), (25, true, 16), (26, true, 11), (27, true, 11), (28, true, 11), (29, true, 16), (30, true, 16), (31, true, 16), (32, true, 16), (33, true, 22), (34, true, 11), (35, true, 16), (36, true, 22), (37, true, 11), (38, true, 11), (39, true, 22), (40, true, 16), (41, true, 6), (42, true, 6), (43, true, 4), (44, true, 16), (45, true, 6), (46, true, 10), (47, true, 2), (48, true, 2), (49, true, 12), (50, true, 5), (51, true, 6), (52, true, 22), (53, true, 22), (54, true, 22), (55, true, 22), (56, true, 22), (58, true, 22), (61, true, 22), (63, true, 22), (64, true, 22), (65, true, 22), (66, true, 22), (67, false, 138)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse62_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

