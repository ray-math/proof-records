import ProofLab.Erdos1011N41S8L5R125J37T2Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse13)
    (cert := [(0, true, 6), (1, true, 10), (2, true, 8), (3, true, 12), (4, true, 2), (7, true, 12), (8, true, 8), (11, true, 8), (12, true, 6), (13, true, 2), (14, true, 12), (19, true, 12), (20, true, 14), (21, true, 2), (27, true, 72), (29, true, 6), (30, true, 14), (32, true, 2), (33, true, 12), (34, true, 8), (35, true, 6), (36, true, 14), (38, true, 6), (39, true, 8), (40, true, 14), (41, true, 28), (43, true, 2), (44, true, 2), (45, true, 6), (46, true, 8), (47, true, 4), (48, true, 14), (50, true, 4), (52, true, 7), (54, true, 10), (56, true, 8), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 4), (61, true, 4), (63, true, 4), (66, false, 2), (67, false, 6), (68, false, 72), (69, true, 26)])
    (bcert := [(1126, false, 4), (1134, false, 4), (1142, false, 4), (1158, false, 4), (1166, false, 4), (1190, false, 4), (1198, false, 4), (1222, false, 4), (1230, false, 4), (1252, false, 4), (1253, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1268, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 4), (1292, false, 4), (1293, false, 4), (1316, false, 4), (1317, false, 4), (1324, false, 4), (1325, false, 4), (1348, false, 4), (1349, false, 4), (1356, false, 4), (1357, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse13)
    (cert := [(0, true, 28), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 12), (7, true, 30), (8, true, 40), (9, true, 22), (10, true, 22), (11, true, 18), (14, true, 18), (15, true, 12), (16, true, 12), (17, true, 10), (18, true, 146), (19, true, 12), (21, true, 128), (22, true, 12), (23, true, 6), (24, true, 6), (25, true, 10), (26, true, 10), (28, true, 18), (29, true, 156), (31, true, 18), (33, true, 18), (34, true, 6), (35, true, 12), (37, true, 18), (40, true, 18), (42, true, 36), (43, true, 6), (44, true, 4), (46, true, 18), (49, true, 18), (50, true, 8), (51, true, 2), (52, true, 9), (53, true, 10), (54, true, 168), (55, true, 18), (56, true, 22), (57, true, 10), (59, true, 10), (60, true, 12), (61, true, 10), (62, true, 10), (64, true, 12), (65, true, 146), (66, false, 128), (67, false, 156), (68, true, 18), (69, false, 18)])
    (bcert := [(1126, false, 10), (1134, false, 10), (1142, false, 10), (1158, false, 10), (1166, false, 10), (1190, false, 10), (1198, false, 10), (1206, false, 10), (1222, false, 10), (1230, false, 10), (1252, false, 12), (1253, false, 12), (1256, false, 12), (1260, false, 12), (1261, false, 12), (1268, false, 12), (1272, false, 2), (1284, false, 12), (1288, false, 12), (1292, false, 12), (1300, false, 2), (1304, false, 2), (1316, false, 12), (1317, false, 12), (1320, false, 12), (1324, false, 12), (1325, false, 12), (1332, false, 12), (1336, false, 2), (1348, false, 12), (1352, false, 12), (1356, false, 12), (1364, false, 2), (1368, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
