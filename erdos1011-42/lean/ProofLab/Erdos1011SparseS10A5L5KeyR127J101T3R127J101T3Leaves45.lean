import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse45

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse45)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 6), (8, true, 8), (9, true, 14), (10, true, 11), (11, true, 11), (12, true, 11), (13, true, 6), (14, true, 8), (15, true, 14), (16, true, 12), (17, true, 2), (18, true, 14), (19, true, 14), (20, true, 11), (21, true, 11), (22, true, 11), (23, true, 14), (24, true, 4), (25, true, 10), (26, true, 14), (27, true, 14), (28, true, 11), (29, true, 11), (30, true, 11), (31, true, 14), (32, true, 14), (33, true, 14), (34, true, 14), (35, true, 11), (36, true, 11), (37, true, 11), (38, true, 12), (39, true, 2), (40, true, 11), (41, true, 11), (42, true, 11), (43, true, 11), (44, true, 22), (45, true, 14), (46, true, 14), (47, true, 14), (48, true, 6), (49, true, 8), (50, true, 14), (51, true, 3), (52, true, 8), (53, true, 22), (54, true, 22), (55, true, 22), (56, true, 22), (57, true, 22), (60, true, 22), (61, true, 22), (62, true, 11), (63, true, 22), (64, true, 22), (65, true, 11), (68, false, 118), (69, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse45_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

