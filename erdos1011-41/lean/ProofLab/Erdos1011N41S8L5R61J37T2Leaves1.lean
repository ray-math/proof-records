import ProofLab.Erdos1011N41S8L5R61J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse1)
    (cert := [(0, true, 41), (1, true, 5), (2, true, 54), (3, true, 18), (4, true, 41), (5, true, 19), (7, true, 23), (9, true, 17), (10, true, 18), (11, true, 18), (13, true, 40), (14, true, 40), (17, true, 6), (18, true, 23), (19, true, 11), (20, true, 18), (21, true, 246), (22, true, 196), (24, true, 40), (25, true, 210), (26, true, 187), (30, true, 40), (31, true, 18), (33, true, 40), (34, true, 40), (35, true, 59), (36, true, 19), (37, true, 2), (38, true, 23), (39, true, 17), (40, true, 80), (42, true, 17), (43, true, 23), (45, true, 5), (46, true, 12), (47, true, 23), (49, true, 40), (50, true, 80), (52, true, 18), (53, true, 20), (54, true, 41), (55, true, 59), (56, true, 23), (57, true, 18), (58, true, 18), (59, true, 18), (60, true, 18), (61, true, 18), (62, true, 18), (63, true, 18), (64, true, 18), (65, true, 246), (66, false, 196), (67, true, 210), (68, false, 227)])
    (bcert := [(1188, false, 18), (1189, false, 18), (1192, false, 18), (1196, false, 18), (1197, false, 18), (1204, false, 18), (1220, false, 18), (1224, false, 18), (1228, false, 18), (1252, false, 18), (1253, false, 18), (1256, false, 18), (1260, false, 18), (1261, false, 18), (1268, false, 18), (1284, false, 18), (1288, false, 18), (1292, false, 18), (1316, false, 18), (1317, false, 18), (1320, false, 18), (1324, false, 18), (1325, false, 18), (1332, false, 18), (1348, false, 18), (1352, false, 18), (1356, false, 18)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse1)
    (cert := [(0, true, 8), (1, true, 8), (4, true, 8), (6, true, 8), (7, true, 8), (8, true, 2), (9, true, 6), (12, true, 6), (13, true, 8), (14, true, 4), (15, true, 2), (16, true, 8), (17, true, 8), (19, true, 6), (22, true, 42), (23, true, 6), (24, true, 8), (27, true, 4), (28, true, 2), (29, true, 8), (30, true, 14), (32, true, 120), (33, true, 14), (34, true, 14), (37, true, 28), (39, true, 14), (41, true, 28), (43, true, 8), (44, true, 6), (45, true, 8), (48, true, 6), (49, true, 14), (51, true, 28), (53, true, 7), (54, true, 8), (55, true, 8), (56, true, 8), (66, false, 42), (69, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
