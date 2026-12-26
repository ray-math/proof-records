import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T2R255J229T2Sparse5

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t2_sparse5)
    (cert := [(0, true, 40), (1, true, 40), (2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 10), (9, true, 20), (10, true, 20), (11, true, 20), (12, true, 10), (13, true, 10), (14, true, 40), (15, true, 40), (16, true, 40), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 40), (21, true, 20), (22, true, 40), (23, true, 20), (24, true, 20), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 24), (31, true, 24), (32, true, 12), (33, true, 20), (34, true, 20), (35, true, 20), (36, true, 40), (37, true, 24), (38, true, 24), (39, true, 12), (40, true, 4), (41, true, 44), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 5), (53, true, 15), (54, true, 40), (55, true, 40), (56, true, 40), (57, true, 40), (58, true, 40), (59, true, 30), (60, true, 40), (64, true, 40), (65, true, 40), (66, true, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

