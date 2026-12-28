import ProofLab.Erdos1011N41S8L5R125J37T2Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse18)
    (cert := [(0, true, 36), (1, true, 14), (2, true, 14), (3, true, 4), (6, true, 18), (7, true, 9), (8, true, 9), (12, true, 15), (13, true, 9), (15, true, 18), (16, true, 56), (18, true, 23), (20, true, 33), (21, true, 38), (23, true, 3), (26, true, 18), (27, true, 18), (28, true, 18), (30, true, 9), (31, true, 16), (32, true, 11), (34, true, 36), (35, true, 24), (36, true, 3), (40, true, 3), (43, true, 18), (44, true, 3), (46, true, 3), (49, true, 9), (50, true, 16), (51, true, 11), (52, true, 2), (58, true, 18), (61, true, 3), (62, true, 4), (63, true, 5), (64, true, 3), (66, true, 3), (70, true, 9), (71, true, 21), (72, true, 44), (73, true, 14), (75, true, 21), (76, true, 3), (77, true, 3), (79, true, 3), (83, true, 3), (84, true, 3), (86, true, 3), (88, true, 18), (89, true, 3), (91, true, 3), (92, true, 15), (96, true, 56), (97, false, 23), (98, true, 18), (99, true, 71), (100, false, 20), (101, true, 27), (102, true, 18)])
    (bcert := [(1126, false, 3), (1134, false, 3), (1142, false, 3), (1158, false, 3), (1166, false, 3), (1190, false, 3), (1198, false, 3), (1206, false, 3), (1222, false, 3), (1230, false, 3), (1252, false, 18), (1253, false, 18), (1256, false, 18), (1257, false, 18), (1260, false, 18), (1268, false, 18), (1272, false, 18), (1284, false, 18), (1285, false, 3), (1288, false, 3), (1289, false, 3), (1292, false, 15), (1300, false, 18), (1304, false, 3), (1316, false, 18), (1324, false, 18), (1332, false, 18), (1348, false, 15), (1356, false, 15), (1364, false, 15)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse18)
    (cert := [(0, true, 49), (4, true, 80), (5, true, 8), (6, true, 51), (7, true, 8), (8, true, 8), (9, true, 4), (10, true, 16), (11, true, 2), (13, true, 8), (14, true, 19), (15, true, 37), (16, true, 143), (17, true, 16), (18, true, 111), (19, true, 19), (20, true, 16), (22, true, 16), (23, true, 24), (24, true, 16), (25, true, 2), (26, true, 40), (28, true, 16), (29, true, 4), (30, true, 8), (31, true, 24), (33, true, 256), (37, true, 24), (38, true, 2), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 12), (43, true, 8), (45, true, 21), (47, true, 56), (48, true, 21), (49, true, 8), (51, true, 24), (53, true, 64), (54, true, 64), (55, true, 72), (56, true, 80), (57, true, 40), (59, true, 32), (60, true, 18), (63, true, 12), (65, true, 21), (67, true, 56), (68, true, 21), (69, true, 4), (70, true, 4), (71, true, 72), (72, true, 180), (73, true, 16), (74, true, 2), (75, true, 89), (78, true, 19), (79, true, 54), (80, true, 19), (81, true, 16), (82, true, 16), (85, true, 19), (86, true, 54), (87, true, 19), (88, true, 35), (89, true, 54), (90, true, 35), (93, true, 16), (94, true, 3), (95, true, 16), (96, true, 143), (97, false, 114), (98, true, 16), (99, true, 16), (100, true, 304), (101, false, 264)])
    (bcert := [(1126, false, 54), (1134, false, 54), (1142, false, 54), (1158, false, 54), (1166, false, 54), (1190, false, 54), (1198, false, 54), (1206, false, 38), (1222, false, 54), (1230, false, 54), (1252, false, 35), (1253, false, 35), (1256, false, 35), (1260, false, 35), (1261, false, 35), (1268, false, 35), (1284, false, 35), (1285, false, 19), (1288, false, 16), (1292, false, 35), (1293, false, 19), (1316, false, 35), (1317, false, 35), (1320, false, 19), (1324, false, 35), (1325, false, 35), (1332, false, 19), (1348, false, 35), (1349, false, 19), (1352, false, 16), (1356, false, 35), (1357, false, 19)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
