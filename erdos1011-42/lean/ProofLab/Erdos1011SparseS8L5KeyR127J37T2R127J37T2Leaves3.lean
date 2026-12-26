import ProofLab.Erdos1011SparseS8L5KeyR127J37T2R127J37T2Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse3)
    (cert := [(7, true, 2), (22, true, 7), (27, true, 1), (33, true, 1), (35, true, 3), (49, true, 2), (53, true, 1), (63, false, 7)])
    (bcert := [(137, false, 1), (230, false, 1), (236, false, 1), (244, false, 1), (264, false, 1), (292, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse3)
    (cert := [(7, true, 2), (25, true, 7), (28, true, 1), (34, true, 1), (36, true, 3), (51, true, 2), (53, true, 1), (64, false, 7)])
    (bcert := [(137, false, 1), (230, false, 1), (236, false, 1), (244, false, 1), (261, false, 1), (292, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse3)
    (cert := [(0, true, 314), (1, true, 122), (2, true, 58), (3, true, 256), (4, true, 64), (5, true, 314), (6, true, 250), (8, true, 64), (9, true, 64), (10, true, 64), (11, true, 378), (12, true, 378), (13, true, 50), (14, true, 14), (15, true, 250), (16, true, 64), (17, true, 64), (18, true, 64), (19, true, 64), (20, true, 64), (21, true, 64), (23, true, 250), (24, true, 194), (26, true, 250), (29, true, 194), (30, true, 138), (31, true, 194), (32, true, 138), (37, true, 250), (38, true, 194), (39, true, 138), (40, true, 46), (41, true, 92), (42, true, 46), (43, true, 92), (44, true, 82), (45, true, 56), (46, true, 48), (47, true, 90), (48, true, 186), (50, true, 8), (52, true, 69), (54, true, 56), (55, true, 256), (56, true, 378), (57, true, 250), (58, true, 64), (59, true, 64), (60, true, 64), (61, true, 756), (62, true, 250), (63, true, 250), (64, true, 250)])
    (bcert := [(1252, false, 64), (1253, false, 64), (1254, false, 64), (1256, false, 64), (1260, false, 64), (1261, false, 64), (1262, false, 64), (1268, false, 64), (1270, false, 64), (1284, false, 64), (1286, false, 64), (1288, false, 64), (1292, false, 64), (1294, false, 64), (1316, false, 64), (1317, false, 64), (1318, false, 64), (1320, false, 64), (1324, false, 64), (1325, false, 64), (1326, false, 64), (1332, false, 64), (1334, false, 64), (1348, false, 64), (1350, false, 64), (1352, false, 64), (1356, false, 64), (1358, false, 64)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

