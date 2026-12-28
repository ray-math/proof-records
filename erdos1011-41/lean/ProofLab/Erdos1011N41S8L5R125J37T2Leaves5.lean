import ProofLab.Erdos1011N41S8L5R125J37T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse5)
    (cert := [(0, true, 20), (2, true, 32), (4, true, 10), (5, true, 20), (6, true, 10), (7, true, 10), (8, true, 18), (9, true, 22), (11, true, 8), (12, true, 10), (13, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 2), (19, true, 2), (20, true, 110), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 12), (29, true, 10), (30, true, 28), (32, true, 72), (35, true, 38), (36, true, 20), (37, true, 8), (38, true, 10), (41, true, 20), (42, true, 10), (43, true, 12), (44, true, 4), (45, true, 12), (46, true, 2), (47, true, 12), (48, true, 2), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 20), (54, true, 1), (55, true, 8), (56, true, 30), (57, true, 20), (58, true, 10), (59, true, 40), (60, true, 10), (61, true, 20), (62, true, 10), (63, true, 10), (64, true, 10), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 10), (70, true, 10), (71, false, 110), (72, false, 32), (73, false, 30), (74, true, 20), (75, true, 12), (76, false, 82)])
    (bcert := [(1126, false, 20), (1134, false, 20), (1142, false, 20), (1158, false, 20), (1166, false, 20), (1190, false, 20), (1198, false, 20), (1206, false, 20), (1222, false, 10), (1230, false, 10), (1252, false, 20), (1253, false, 20), (1256, false, 20), (1257, false, 20), (1260, false, 20), (1261, false, 20), (1268, false, 20), (1272, false, 10), (1284, false, 20), (1285, false, 20), (1288, false, 20), (1289, false, 20), (1292, false, 20), (1293, false, 20), (1300, false, 10), (1304, false, 10), (1316, false, 20), (1317, false, 10), (1324, false, 20), (1325, false, 10), (1332, false, 10), (1348, false, 10), (1349, false, 10), (1356, false, 10), (1357, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse5)
    (cert := [(0, true, 12), (1, true, 6), (2, true, 8), (3, true, 6), (5, true, 6), (6, true, 6), (7, true, 7), (10, true, 14), (12, true, 3), (13, true, 3), (14, true, 1), (15, true, 3), (17, true, 6), (20, true, 41), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 5), (25, true, 6), (27, true, 1), (28, true, 6), (29, true, 3), (31, true, 9), (33, true, 35), (34, true, 9), (36, true, 34), (38, true, 6), (39, true, 27), (40, true, 5), (42, true, 3), (44, true, 4), (45, true, 5), (49, true, 2), (50, true, 5), (51, true, 3), (52, true, 5), (53, true, 5), (55, true, 3), (56, true, 11), (57, true, 11), (58, true, 6), (59, true, 11), (61, true, 5), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 6), (67, true, 5), (68, true, 5), (69, true, 1), (71, false, 41), (72, false, 6), (73, false, 8), (74, true, 34), (75, true, 6), (76, true, 32), (77, false, 27)])
    (bcert := [(1126, false, 5), (1134, false, 5), (1142, false, 5), (1158, false, 5), (1166, false, 5), (1190, false, 5), (1198, false, 5), (1206, false, 5), (1252, false, 6), (1253, false, 6), (1256, false, 6), (1257, false, 6), (1260, false, 6), (1261, false, 6), (1268, false, 6), (1284, false, 6), (1285, false, 6), (1288, false, 6), (1289, false, 6), (1292, false, 6), (1293, false, 6), (1300, false, 1), (1316, false, 6), (1324, false, 6), (1332, false, 6), (1348, false, 1), (1356, false, 1), (1364, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
