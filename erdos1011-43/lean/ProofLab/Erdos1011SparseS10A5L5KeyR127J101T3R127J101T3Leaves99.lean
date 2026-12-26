import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse99

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf99 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse99)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 10), (8, true, 6), (9, true, 6), (10, true, 10), (11, true, 21), (12, true, 21), (13, true, 21), (14, true, 16), (15, true, 2), (16, true, 14), (17, true, 16), (18, true, 16), (19, true, 6), (20, true, 10), (21, true, 21), (22, true, 21), (23, true, 21), (24, true, 16), (25, true, 10), (26, true, 6), (27, true, 6), (28, true, 10), (29, true, 16), (30, true, 21), (31, true, 21), (32, true, 21), (33, true, 16), (34, true, 16), (35, true, 16), (36, true, 16), (37, true, 21), (38, true, 21), (39, true, 21), (40, true, 14), (41, true, 2), (42, true, 21), (43, true, 21), (44, true, 21), (45, true, 21), (46, true, 42), (47, true, 16), (48, true, 16), (49, true, 16), (50, true, 16), (51, true, 16), (52, true, 16), (53, true, 5), (54, true, 42), (55, true, 42), (56, true, 42), (57, true, 42), (58, true, 42), (59, true, 42), (64, true, 42), (65, true, 42), (66, true, 42), (68, true, 42), (69, true, 42), (70, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse99_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

