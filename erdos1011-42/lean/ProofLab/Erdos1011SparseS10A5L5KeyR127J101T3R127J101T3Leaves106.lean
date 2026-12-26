import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse106

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf106 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse106)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 18), (8, true, 18), (9, true, 11), (10, true, 11), (11, true, 11), (12, true, 18), (13, true, 18), (14, true, 4), (15, true, 4), (16, true, 10), (17, true, 18), (18, true, 8), (19, true, 8), (20, true, 2), (21, true, 11), (22, true, 11), (23, true, 11), (24, true, 18), (25, true, 18), (26, true, 18), (27, true, 18), (28, true, 11), (29, true, 11), (30, true, 11), (31, true, 4), (32, true, 14), (33, true, 18), (34, true, 4), (35, true, 14), (36, true, 18), (37, true, 22), (38, true, 11), (39, true, 18), (40, true, 22), (41, true, 11), (42, true, 11), (43, true, 11), (44, true, 11), (45, true, 18), (46, true, 18), (47, true, 18), (48, true, 18), (49, true, 4), (50, true, 12), (51, true, 2), (52, true, 7), (53, true, 4), (54, true, 22), (55, true, 22), (56, true, 22), (57, true, 22), (58, true, 22), (59, true, 22), (62, true, 22), (65, true, 22), (66, true, 22), (68, true, 22), (69, false, 158)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse106_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

