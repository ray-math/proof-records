import ProofLab.Erdos1011N41S8L5R61J37T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 4), (11, true, 4), (12, true, 2), (13, true, 6), (17, true, 2), (18, true, 2), (19, true, 2), (23, true, 28), (24, true, 4), (26, true, 24), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 6), (33, true, 4), (35, true, 6), (40, true, 20), (45, true, 6), (46, true, 6), (47, true, 12), (49, true, 2), (50, true, 4), (54, true, 12), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 12), (63, true, 3), (66, true, 2), (67, true, 2), (87, true, 20), (88, false, 28), (89, false, 4), (90, true, 6), (91, false, 4), (92, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse3)
    (cert := [(0, true, 100), (2, true, 140), (3, true, 40), (4, true, 90), (5, true, 50), (6, true, 80), (7, true, 4), (8, true, 40), (9, true, 50), (10, true, 4), (14, true, 4), (15, true, 14), (16, true, 4), (17, true, 46), (18, true, 42), (19, true, 46), (20, true, 10), (21, true, 10), (22, true, 50), (23, true, 648), (24, true, 92), (25, true, 4), (27, true, 130), (31, true, 428), (32, true, 4), (33, true, 378), (34, true, 4), (35, true, 134), (36, true, 10), (37, true, 10), (38, true, 50), (39, true, 4), (41, true, 130), (42, true, 508), (43, true, 140), (44, true, 4), (45, true, 134), (48, true, 130), (51, true, 10), (52, true, 60), (53, true, 60), (55, true, 4), (56, true, 134), (57, true, 144), (58, true, 134), (59, true, 264), (60, true, 10), (61, true, 10), (62, true, 50), (64, true, 2), (65, true, 63), (66, true, 100), (67, true, 136), (68, true, 50), (69, true, 40), (70, true, 50), (71, true, 10), (72, true, 10), (73, true, 10), (74, true, 50), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 50), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 50), (83, true, 40), (84, true, 40), (85, true, 10), (86, true, 40), (87, true, 130), (88, false, 648), (89, false, 92), (90, true, 428), (91, false, 392), (92, true, 778)])
    (bcert := [(1188, false, 40), (1189, false, 40), (1192, false, 40), (1196, false, 40), (1197, false, 30), (1204, false, 40), (1220, false, 40), (1224, false, 40), (1228, false, 30), (1252, false, 40), (1253, false, 40), (1256, false, 40), (1260, false, 40), (1261, false, 30), (1268, false, 40), (1284, false, 40), (1288, false, 40), (1292, false, 30), (1316, false, 40), (1317, false, 40), (1320, false, 40), (1324, false, 40), (1325, false, 30), (1332, false, 40), (1348, false, 40), (1352, false, 40), (1356, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
