import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse105

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf105 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse105)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 18), (8, true, 18), (9, true, 11), (10, true, 11), (11, true, 11), (12, true, 18), (13, true, 18), (14, true, 18), (15, true, 18), (16, true, 4), (17, true, 14), (18, true, 11), (19, true, 11), (20, true, 11), (21, true, 18), (22, true, 2), (23, true, 4), (24, true, 12), (25, true, 18), (26, true, 18), (27, true, 11), (28, true, 11), (29, true, 11), (30, true, 18), (31, true, 18), (32, true, 10), (33, true, 8), (34, true, 18), (35, true, 22), (36, true, 11), (37, true, 18), (38, true, 22), (39, true, 11), (40, true, 11), (41, true, 11), (42, true, 11), (43, true, 18), (44, true, 18), (45, true, 2), (46, true, 12), (47, true, 4), (48, true, 18), (49, true, 4), (50, true, 10), (51, true, 4), (52, true, 7), (53, true, 4), (54, true, 22), (55, true, 22), (56, true, 22), (57, true, 22), (58, true, 22), (59, true, 22), (62, true, 22), (65, true, 22), (66, true, 22), (68, false, 158), (69, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse105_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

