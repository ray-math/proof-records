import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse98

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf98 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse98)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 6), (8, true, 10), (9, true, 16), (10, true, 11), (11, true, 11), (12, true, 11), (13, true, 10), (14, true, 6), (15, true, 4), (16, true, 12), (17, true, 16), (18, true, 16), (19, true, 16), (20, true, 11), (21, true, 11), (22, true, 11), (23, true, 16), (24, true, 2), (25, true, 12), (26, true, 2), (27, true, 16), (28, true, 16), (29, true, 11), (30, true, 11), (31, true, 11), (32, true, 16), (33, true, 16), (34, true, 16), (35, true, 16), (36, true, 11), (37, true, 11), (38, true, 11), (39, true, 10), (40, true, 6), (41, true, 11), (42, true, 11), (43, true, 11), (44, true, 11), (45, true, 22), (46, true, 16), (47, true, 16), (48, true, 16), (49, true, 12), (50, true, 4), (51, true, 16), (52, true, 5), (53, true, 6), (54, true, 22), (55, true, 22), (56, true, 22), (57, true, 22), (58, true, 22), (59, true, 22), (64, true, 22), (65, true, 22), (66, true, 22), (68, true, 22), (69, true, 22), (70, false, 138)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse98_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

