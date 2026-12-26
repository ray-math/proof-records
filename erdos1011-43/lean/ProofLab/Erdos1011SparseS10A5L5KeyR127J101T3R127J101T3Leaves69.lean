import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse69

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse69)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 18), (9, true, 18), (10, true, 11), (11, true, 11), (12, true, 11), (13, true, 18), (14, true, 18), (15, true, 18), (16, true, 18), (17, true, 4), (18, true, 12), (19, true, 2), (20, true, 11), (21, true, 11), (22, true, 11), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 18), (27, true, 11), (28, true, 11), (29, true, 11), (30, true, 18), (31, true, 8), (32, true, 10), (33, true, 18), (34, true, 4), (35, true, 4), (36, true, 10), (37, true, 11), (38, true, 22), (39, true, 4), (40, true, 14), (41, true, 22), (42, true, 11), (43, true, 11), (44, true, 11), (45, true, 11), (46, true, 18), (47, true, 18), (48, true, 14), (49, true, 4), (50, true, 8), (51, true, 10), (52, true, 18), (53, true, 7), (54, true, 4), (55, true, 22), (56, true, 22), (57, true, 22), (58, true, 22), (59, true, 22), (60, true, 22), (61, true, 22), (62, false, 22), (63, true, 22), (64, false, 202), (65, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse69_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

