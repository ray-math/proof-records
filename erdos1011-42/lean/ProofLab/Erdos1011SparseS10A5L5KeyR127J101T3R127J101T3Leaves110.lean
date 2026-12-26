import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse110

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf110 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(38, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(38, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse110)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 10), (8, true, 6), (9, true, 16), (10, true, 21), (11, true, 21), (12, true, 21), (13, true, 16), (14, true, 16), (15, true, 16), (16, true, 16), (17, true, 16), (18, true, 21), (19, true, 21), (20, true, 21), (21, true, 16), (22, true, 16), (23, true, 16), (24, true, 12), (25, true, 4), (26, true, 21), (27, true, 21), (28, true, 21), (29, true, 16), (30, true, 4), (31, true, 2), (32, true, 10), (33, true, 16), (34, true, 8), (35, true, 8), (36, true, 42), (37, true, 21), (38, true, 16), (39, true, 42), (40, true, 21), (41, true, 21), (42, true, 21), (43, true, 21), (44, true, 6), (45, true, 10), (46, true, 16), (47, true, 16), (48, true, 16), (49, true, 2), (50, true, 14), (51, true, 16), (52, true, 5), (53, true, 42), (54, true, 42), (55, true, 42), (56, true, 42), (57, true, 42), (58, true, 42), (60, true, 42), (64, true, 42), (66, true, 21), (67, true, 42), (68, true, 42), (69, true, 21), (71, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse110_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

