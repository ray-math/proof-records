import ProofLab.Erdos1011N41S8L5R61J37T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse5)
    (cert := [(0, true, 32), (1, true, 12), (2, true, 30), (3, true, 32), (5, true, 22), (6, true, 10), (7, true, 34), (8, true, 2), (9, true, 10), (10, true, 10), (11, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 22), (18, true, 16), (19, true, 20), (20, true, 10), (21, true, 212), (22, true, 22), (23, true, 2), (25, true, 28), (27, true, 190), (29, true, 2), (30, true, 2), (31, true, 2), (33, true, 58), (34, true, 10), (35, true, 2), (36, true, 42), (37, true, 42), (38, true, 42), (39, true, 2), (40, true, 58), (43, true, 42), (44, true, 14), (47, true, 22), (48, true, 22), (49, true, 12), (50, true, 2), (51, true, 58), (54, true, 58), (57, true, 58), (58, true, 114), (59, true, 10), (61, true, 1), (62, true, 27), (63, true, 30), (64, true, 42), (65, true, 22), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 10), (73, true, 10), (74, true, 28), (75, false, 212), (76, true, 22), (77, false, 190), (78, true, 126)])
    (bcert := [(1188, false, 10), (1189, false, 10), (1192, false, 10), (1196, false, 10), (1197, false, 10), (1204, false, 10), (1220, false, 10), (1224, false, 10), (1228, false, 10), (1252, false, 10), (1253, false, 10), (1256, false, 10), (1260, false, 10), (1261, false, 10), (1268, false, 10), (1284, false, 10), (1288, false, 10), (1292, false, 10), (1316, false, 10), (1317, false, 10), (1320, false, 10), (1324, false, 10), (1325, false, 10), (1332, false, 10), (1348, false, 10), (1352, false, 10), (1356, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse5)
    (cert := [(0, true, 22), (1, true, 22), (3, true, 22), (4, true, 10), (5, true, 22), (7, true, 4), (12, true, 10), (13, true, 10), (17, true, 22), (18, true, 4), (21, true, 108), (22, true, 22), (24, true, 22), (25, true, 22), (26, true, 10), (28, true, 22), (32, true, 26), (40, true, 26), (41, true, 10), (42, true, 22), (43, true, 2), (45, true, 12), (46, true, 10), (47, true, 12), (48, true, 12), (49, true, 12), (51, true, 26), (52, true, 22), (53, true, 4), (55, true, 8), (56, true, 18), (58, true, 52), (60, true, 10), (62, true, 3), (63, true, 22), (64, true, 22), (65, true, 22), (74, true, 34), (75, false, 108), (76, true, 22), (77, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
