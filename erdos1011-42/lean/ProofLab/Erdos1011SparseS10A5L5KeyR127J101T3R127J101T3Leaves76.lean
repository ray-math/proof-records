import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse76

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse76)
    (cert := [(0, true, 5), (1, true, 20), (2, true, 15), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 5), (8, true, 15), (9, true, 20), (10, true, 20), (11, true, 20), (12, true, 5), (13, true, 5), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 15), (30, true, 5), (31, true, 20), (32, true, 20), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 40), (38, true, 5), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 24), (44, true, 8), (45, true, 20), (46, true, 24), (47, true, 16), (48, true, 20), (49, true, 5), (50, true, 5), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 5), (55, true, 5), (56, true, 20), (57, true, 15), (58, true, 20), (59, true, 20), (60, true, 20), (61, true, 20), (62, true, 20), (65, true, 20), (71, true, 20), (73, false, 155)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse76_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

