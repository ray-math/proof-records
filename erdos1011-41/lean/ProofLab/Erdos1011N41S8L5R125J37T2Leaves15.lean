import ProofLab.Erdos1011N41S8L5R125J37T2Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse15)
    (cert := [(0, true, 74), (1, true, 134), (2, true, 32), (3, true, 118), (4, true, 118), (6, true, 120), (7, true, 286), (8, true, 120), (10, true, 10), (11, true, 16), (12, true, 16), (13, true, 54), (14, true, 28), (15, true, 32), (16, true, 16), (17, true, 60), (18, true, 14), (19, true, 704), (20, true, 60), (21, true, 492), (22, true, 60), (23, true, 152), (24, true, 60), (25, true, 14), (26, true, 14), (27, true, 776), (29, true, 60), (30, true, 100), (31, true, 16), (33, true, 86), (35, true, 16), (36, true, 44), (37, true, 42), (38, true, 100), (39, true, 48), (40, true, 6), (41, true, 54), (42, true, 170), (44, true, 46), (46, true, 12), (47, true, 2), (48, true, 16), (49, true, 86), (50, true, 46), (52, true, 32), (53, true, 32), (56, true, 46), (58, true, 116), (60, true, 46), (63, true, 14), (66, true, 16), (68, true, 19), (69, true, 20), (70, true, 626), (71, true, 60), (72, true, 46), (73, true, 28), (77, true, 14), (83, true, 14), (85, true, 14), (86, true, 14), (87, true, 14), (89, true, 14), (90, true, 704), (91, false, 492), (92, true, 60), (93, false, 152), (94, false, 776)])
    (bcert := [(1126, false, 14), (1134, false, 14), (1142, false, 14), (1158, false, 14), (1166, false, 14), (1190, false, 14), (1198, false, 14), (1206, false, 14), (1222, false, 14), (1230, false, 14), (1252, false, 14), (1253, false, 14), (1256, false, 14), (1260, false, 14), (1261, false, 14), (1268, false, 14), (1284, false, 14), (1288, false, 14), (1292, false, 14), (1316, false, 14), (1317, false, 14), (1320, false, 14), (1324, false, 14), (1325, false, 14), (1332, false, 14), (1348, false, 14), (1352, false, 14), (1356, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse15)
    (cert := [(0, true, 4), (3, true, 5), (4, true, 5), (5, true, 1), (6, true, 4), (7, true, 12), (8, true, 4), (9, true, 4), (11, true, 1), (12, true, 1), (14, true, 2), (16, true, 1), (17, true, 2), (18, true, 2), (19, true, 32), (20, true, 2), (21, true, 24), (22, true, 2), (23, true, 6), (24, true, 2), (25, true, 2), (26, true, 2), (28, true, 3), (29, true, 2), (31, true, 1), (32, true, 3), (34, true, 19), (37, true, 4), (39, true, 1), (43, true, 2), (45, true, 1), (47, true, 3), (48, true, 1), (49, true, 3), (51, true, 1), (52, true, 1), (54, true, 3), (55, true, 1), (57, true, 1), (59, true, 1), (61, true, 1), (62, true, 1), (64, true, 3), (65, true, 1), (67, true, 1), (69, true, 4), (70, true, 30), (71, true, 2), (73, true, 4), (74, true, 1), (75, true, 1), (76, true, 1), (77, true, 3), (78, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 3), (84, true, 1), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 1), (89, true, 1), (90, true, 32), (91, false, 24), (92, true, 2), (93, false, 6), (94, true, 3), (95, false, 20)])
    (bcert := [(1126, false, 2), (1134, false, 2), (1142, false, 2), (1158, false, 2), (1166, false, 2), (1190, false, 2), (1198, false, 2), (1206, false, 2), (1222, false, 2), (1230, false, 2), (1252, false, 2), (1253, false, 2), (1256, false, 2), (1257, false, 1), (1260, false, 2), (1261, false, 2), (1268, false, 2), (1284, false, 2), (1285, false, 1), (1288, false, 2), (1289, false, 1), (1292, false, 1), (1316, false, 2), (1317, false, 2), (1320, false, 1), (1324, false, 2), (1325, false, 2), (1332, false, 1), (1348, false, 1), (1352, false, 1), (1356, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
