import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse83

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf83 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse83)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 36), (8, true, 18), (9, true, 36), (10, true, 18), (11, true, 126), (12, true, 126), (13, true, 126), (14, true, 54), (15, true, 54), (16, true, 18), (17, true, 36), (18, true, 54), (19, true, 18), (20, true, 36), (21, true, 126), (22, true, 14), (23, true, 112), (24, true, 126), (25, true, 54), (26, true, 54), (27, true, 36), (28, true, 18), (29, true, 36), (30, true, 18), (31, true, 14), (32, true, 112), (33, true, 126), (34, true, 126), (35, true, 54), (36, true, 18), (37, true, 36), (38, true, 54), (39, true, 54), (40, true, 14), (41, true, 140), (42, true, 70), (43, true, 28), (44, true, 54), (45, true, 140), (46, true, 14), (47, true, 70), (48, true, 28), (49, true, 14), (50, true, 140), (51, true, 252), (52, true, 126), (53, true, 54), (54, true, 54), (55, true, 18), (56, true, 36), (57, true, 54), (58, true, 54), (59, true, 54), (60, true, 9), (61, true, 126), (62, true, 126), (63, true, 126), (64, true, 126), (65, true, 126), (68, true, 126), (69, true, 126), (72, true, 126), (74, false, 630)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse83_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

