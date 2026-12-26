import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T4R255J229T4Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t4_sparse1)
    (cert := [(0, true, 40), (1, true, 40), (2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 40), (9, true, 14), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 14), (14, true, 12), (15, true, 2), (16, true, 40), (17, true, 40), (18, true, 40), (19, true, 14), (20, true, 14), (21, true, 14), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 14), (26, true, 12), (27, true, 2), (28, true, 12), (29, true, 2), (30, true, 14), (31, true, 12), (32, true, 2), (33, true, 24), (34, true, 24), (35, true, 12), (36, true, 20), (37, true, 20), (38, true, 20), (39, true, 40), (40, true, 24), (41, true, 24), (42, true, 12), (43, true, 4), (44, true, 44), (45, true, 14), (46, true, 14), (47, true, 14), (48, true, 10), (49, true, 4), (50, true, 14), (51, true, 14), (52, true, 14), (53, true, 14), (54, true, 6), (55, true, 8), (56, true, 14), (57, true, 7), (58, true, 13), (59, true, 40), (60, true, 40), (61, true, 40), (62, true, 40), (63, true, 40), (64, true, 26), (66, true, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

