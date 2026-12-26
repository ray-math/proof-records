import ProofLab.Erdos1011SparseS8L5KeyR111J101T2R111J101T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J101t2_sparse1)
    (cert := [(0, true, 11), (1, true, 2), (2, true, 2), (3, true, 11), (4, true, 9), (5, true, 8), (6, true, 10), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 3), (12, true, 10), (13, true, 10), (14, true, 2), (15, true, 1), (16, true, 1), (17, true, 2), (18, true, 10), (19, true, 10), (20, true, 9), (21, true, 1), (22, true, 1), (23, true, 2), (24, true, 11), (25, true, 2), (26, true, 1), (27, true, 2), (28, true, 2), (29, true, 1), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 10), (34, true, 2), (35, true, 3), (36, true, 2), (37, true, 2), (38, true, 10), (39, true, 2), (40, true, 2), (41, true, 3), (42, true, 11), (43, true, 11), (44, true, 10), (45, true, 12), (46, true, 12), (47, true, 8), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (55, true, 3), (57, true, 20)])
    (bcert := [(246, false, 6), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1284, false, 1), (1286, false, 1), (1288, false, 1), (1316, false, 1), (1318, false, 1), (1320, false, 1), (1348, false, 1), (1350, false, 1), (1352, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

