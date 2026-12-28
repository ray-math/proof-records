import ProofLab.Erdos1011N41S8L5R61J37T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse1)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 6), (3, true, 1), (4, true, 2), (5, true, 2), (6, true, 2), (12, true, 2), (13, true, 2), (17, true, 1), (20, true, 2), (21, true, 8), (23, true, 6), (27, true, 2), (31, true, 1), (33, true, 1), (35, true, 2), (38, true, 4), (41, true, 2), (44, true, 2), (45, true, 2), (47, true, 1), (48, true, 1), (51, true, 1), (52, true, 1), (53, true, 2), (57, true, 1), (58, true, 2), (59, true, 1), (60, true, 2), (69, false, 8), (70, true, 2), (71, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse1)
    (cert := [(0, true, 6), (1, true, 2), (2, true, 5), (4, true, 6), (6, true, 4), (7, true, 2), (8, true, 8), (9, true, 2), (10, true, 2), (11, true, 8), (12, true, 4), (14, true, 12), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 2), (19, true, 8), (22, true, 56), (24, true, 1), (25, true, 8), (26, true, 3), (28, true, 12), (29, true, 14), (30, true, 12), (32, true, 2), (34, true, 12), (36, true, 12), (37, true, 4), (38, true, 5), (39, true, 15), (40, true, 19), (42, true, 4), (43, true, 11), (44, true, 9), (46, true, 12), (49, true, 12), (50, true, 12), (54, true, 24), (55, true, 2), (56, true, 6), (58, true, 6), (59, true, 8), (60, true, 4), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (70, false, 8), (71, false, 56), (72, false, 14), (73, false, 31)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1192, false, 2), (1196, false, 2), (1197, false, 2), (1204, false, 2), (1220, false, 2), (1224, false, 2), (1228, false, 2), (1252, false, 2), (1253, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1268, false, 2), (1284, false, 2), (1288, false, 2), (1292, false, 2), (1316, false, 2), (1317, false, 2), (1320, false, 2), (1324, false, 2), (1325, false, 2), (1332, false, 2), (1348, false, 2), (1352, false, 2), (1356, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
