import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse109

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf109 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(38, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(38, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse109)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 16), (8, true, 16), (9, true, 11), (10, true, 11), (11, true, 11), (12, true, 16), (13, true, 16), (14, true, 16), (15, true, 16), (16, true, 12), (17, true, 4), (18, true, 11), (19, true, 11), (20, true, 11), (21, true, 16), (22, true, 16), (23, true, 16), (24, true, 16), (25, true, 11), (26, true, 11), (27, true, 11), (28, true, 16), (29, true, 6), (30, true, 10), (31, true, 10), (32, true, 6), (33, true, 4), (34, true, 12), (35, true, 22), (36, true, 11), (37, true, 6), (38, true, 10), (39, true, 22), (40, true, 11), (41, true, 11), (42, true, 11), (43, true, 11), (44, true, 16), (45, true, 16), (46, true, 10), (47, true, 6), (48, true, 4), (49, true, 12), (50, true, 16), (51, true, 5), (52, true, 6), (53, true, 22), (54, true, 22), (55, true, 22), (56, true, 22), (57, true, 22), (58, true, 22), (60, true, 22), (64, true, 22), (66, true, 11), (67, true, 22), (68, true, 22), (69, true, 11), (71, false, 138)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse109_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

