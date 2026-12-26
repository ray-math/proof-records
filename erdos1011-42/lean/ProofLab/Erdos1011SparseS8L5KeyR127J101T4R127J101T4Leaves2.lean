import ProofLab.Erdos1011SparseS8L5KeyR127J101T4R127J101T4Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t4_sparse2)
    (cert := [(0, true, 22), (1, true, 10), (2, true, 8), (3, true, 22), (4, true, 18), (5, true, 18), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 22), (13, true, 18), (14, true, 20), (15, true, 18), (16, true, 12), (17, true, 4), (18, true, 2), (19, true, 18), (20, true, 22), (21, true, 2), (22, true, 4), (23, true, 2), (24, true, 2), (25, true, 22), (26, true, 2), (27, true, 2), (28, true, 18), (29, true, 2), (30, true, 2), (31, true, 9), (32, true, 26), (33, true, 26), (34, true, 22), (35, true, 22), (36, true, 26), (37, true, 10), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 6), (50, true, 4), (51, true, 22), (52, true, 20), (53, true, 22)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1268, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1286, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1348, false, 2), (1349, false, 2), (1350, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

