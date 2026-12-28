import ProofLab.Erdos1011N41S8L5R125J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse1)
    (cert := [(1, true, 1), (3, true, 1), (4, true, 3), (5, true, 2), (7, true, 8), (8, true, 2), (9, true, 1), (15, true, 2), (19, true, 11), (23, true, 2), (24, true, 2), (26, true, 1), (27, true, 8), (35, true, 5), (38, true, 3), (42, true, 5), (48, true, 1), (49, true, 2), (51, true, 2), (52, true, 2), (55, true, 2), (57, true, 4), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (66, false, 11), (67, false, 1), (68, false, 2), (69, true, 5), (70, false, 1), (71, false, 8), (72, true, 3), (73, false, 5)])
    (bcert := [(1126, false, 2), (1134, false, 2), (1142, false, 2), (1158, false, 2), (1166, false, 2), (1174, false, 2), (1190, false, 2), (1198, false, 2), (1252, false, 2), (1253, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1268, false, 2), (1272, false, 2), (1284, false, 2), (1288, false, 2), (1292, false, 2), (1300, false, 2), (1304, false, 2), (1316, false, 2), (1317, false, 2), (1324, false, 2), (1325, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse1)
    (cert := [(0, true, 21), (1, true, 10), (2, true, 15), (4, true, 36), (5, true, 25), (6, true, 25), (10, true, 35), (11, true, 3), (12, true, 14), (13, true, 14), (14, true, 14), (16, true, 10), (17, true, 14), (18, true, 10), (19, true, 60), (20, true, 10), (21, true, 10), (22, true, 10), (24, true, 10), (25, true, 10), (27, true, 62), (28, true, 14), (29, true, 14), (30, true, 6), (31, true, 36), (32, true, 14), (33, true, 11), (34, true, 31), (35, true, 55), (36, true, 14), (37, true, 35), (38, true, 44), (39, true, 14), (40, true, 11), (41, true, 31), (43, true, 35), (44, true, 20), (45, true, 14), (46, true, 16), (47, true, 26), (48, true, 15), (50, true, 28), (53, true, 14), (54, true, 25), (55, true, 25), (56, true, 25), (57, true, 10), (62, true, 10), (64, true, 10), (66, false, 60), (67, false, 43), (68, false, 28), (69, true, 55), (71, false, 62), (72, true, 65), (73, true, 35), (74, false, 20)])
    (bcert := [(1252, false, 10), (1253, false, 10), (1256, false, 10), (1257, false, 10), (1260, false, 10), (1261, false, 10), (1268, false, 10), (1284, false, 10), (1285, false, 10), (1288, false, 10), (1289, false, 10), (1292, false, 10), (1293, false, 10), (1300, false, 10), (1316, false, 10), (1324, false, 10), (1332, false, 10), (1348, false, 10), (1356, false, 10), (1364, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
