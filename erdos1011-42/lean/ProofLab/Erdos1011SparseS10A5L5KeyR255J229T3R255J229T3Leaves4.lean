import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T3R255J229T3Sparse4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t3_sparse4)
    (cert := [(0, true, 40), (1, true, 40), (2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 14), (9, true, 20), (10, true, 20), (11, true, 20), (12, true, 14), (13, true, 6), (14, true, 8), (15, true, 40), (16, true, 40), (17, true, 40), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 20), (22, true, 20), (23, true, 20), (24, true, 14), (25, true, 10), (26, true, 4), (27, true, 14), (28, true, 2), (29, true, 12), (30, true, 14), (31, true, 24), (32, true, 24), (33, true, 12), (34, true, 24), (35, true, 24), (36, true, 12), (37, true, 4), (38, true, 44), (39, true, 20), (40, true, 20), (41, true, 20), (42, true, 40), (43, true, 10), (44, true, 4), (45, true, 12), (46, true, 2), (47, true, 14), (48, true, 14), (49, true, 14), (50, true, 14), (51, true, 6), (52, true, 8), (53, true, 14), (54, true, 14), (55, true, 14), (56, true, 7), (57, true, 13), (58, true, 40), (59, true, 40), (60, true, 40), (61, true, 40), (62, true, 40), (63, true, 26), (64, true, 40), (65, true, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

