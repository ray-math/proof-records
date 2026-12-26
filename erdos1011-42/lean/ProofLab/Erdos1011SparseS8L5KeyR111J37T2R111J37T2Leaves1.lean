import ProofLab.Erdos1011SparseS8L5KeyR111J37T2R111J37T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 37 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 37 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J37t2_sparse1)
    (cert := [(0, true, 210), (1, true, 169), (2, true, 210), (3, true, 180), (4, true, 90), (5, true, 177), (6, true, 3), (7, true, 90), (8, true, 3), (9, true, 30), (10, true, 3), (11, true, 11), (12, true, 11), (13, true, 8), (14, true, 90), (15, true, 180), (16, true, 90), (17, true, 30), (18, true, 30), (19, true, 30), (20, true, 30), (21, true, 30), (22, true, 90), (23, true, 3), (24, true, 90), (25, true, 90), (26, true, 90), (27, true, 90), (28, true, 3), (29, true, 3), (30, true, 3), (31, true, 108), (32, true, 75), (33, true, 3), (34, true, 30), (35, true, 84), (36, true, 99), (37, true, 90), (38, true, 30), (39, true, 120), (40, true, 120), (41, true, 180), (42, true, 69), (43, true, 24), (44, true, 30), (45, true, 93), (46, true, 3), (47, true, 87), (48, true, 210), (49, true, 207), (50, true, 180), (51, true, 30), (52, true, 30), (53, true, 30), (54, true, 30), (55, true, 30), (56, true, 30), (57, true, 30), (58, true, 270)])
    (bcert := [(1252, false, 30), (1253, false, 30), (1254, false, 30), (1256, false, 30), (1257, false, 30), (1260, false, 30), (1262, false, 30), (1284, false, 30), (1285, false, 30), (1288, false, 30), (1289, false, 30), (1316, false, 30), (1317, false, 30), (1318, false, 30), (1320, false, 30), (1321, false, 30), (1324, false, 30), (1326, false, 30), (1348, false, 30), (1349, false, 30), (1352, false, 30), (1353, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

