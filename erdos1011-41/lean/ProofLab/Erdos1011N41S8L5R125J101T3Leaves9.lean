import ProofLab.Erdos1011N41S8L5R125J101T3Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse9)
    (cert := [(0, true, 61), (2, true, 40), (3, true, 32), (4, true, 14), (5, true, 14), (6, true, 12), (7, true, 7), (9, true, 10), (11, true, 22), (12, true, 7), (15, true, 10), (16, true, 22), (18, true, 17), (20, true, 4), (21, true, 6), (24, true, 50), (26, true, 14), (27, true, 1), (29, true, 28), (30, true, 14), (31, true, 25), (32, true, 3), (34, true, 158), (35, true, 124), (36, true, 120), (37, true, 1), (38, true, 7), (40, true, 10), (41, true, 11), (42, true, 7), (44, true, 32), (45, true, 36), (46, true, 19), (47, true, 172), (49, true, 14), (50, true, 110), (56, true, 11), (58, true, 17), (59, true, 10), (63, true, 7), (64, true, 67), (65, true, 57), (66, true, 49), (67, true, 39), (68, true, 179), (69, true, 14), (70, true, 1), (71, true, 18), (72, true, 7), (73, true, 10), (74, true, 7), (76, true, 17), (77, true, 10), (78, true, 7), (79, true, 10), (80, true, 10), (81, true, 7), (84, true, 10), (85, true, 17), (86, true, 10), (88, true, 10), (89, true, 11), (90, true, 18), (91, true, 7), (95, true, 18), (97, true, 50), (99, true, 158), (100, false, 110), (102, true, 259), (103, true, 244)])
    (bcert := [(1126, false, 18), (1134, false, 18), (1142, false, 18), (1158, false, 18), (1190, false, 18), (1222, false, 8), (1252, false, 18), (1253, false, 18), (1254, false, 18), (1256, false, 18), (1257, false, 18), (1260, false, 18), (1268, false, 18), (1272, false, 8), (1284, false, 18), (1285, false, 18), (1286, false, 18), (1288, false, 18), (1289, false, 18), (1292, false, 11), (1300, false, 8), (1304, false, 8), (1316, false, 18), (1317, false, 8), (1318, false, 18), (1320, false, 8), (1321, false, 8), (1324, false, 11), (1332, false, 18), (1336, false, 8), (1348, false, 8), (1349, false, 8), (1350, false, 8), (1352, false, 8), (1353, false, 8), (1356, false, 1), (1364, false, 8), (1368, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse9)
    (cert := [(0, true, 14), (1, true, 2), (2, true, 1), (3, true, 24), (4, true, 6), (5, true, 6), (7, true, 1), (8, true, 1), (10, true, 4), (13, true, 1), (14, true, 14), (17, true, 1), (19, true, 1), (22, true, 2), (23, true, 5), (24, true, 10), (25, true, 9), (26, true, 6), (28, true, 1), (29, true, 9), (30, true, 6), (31, true, 8), (33, true, 2), (38, true, 1), (39, true, 1), (43, true, 1), (45, true, 1), (48, true, 4), (51, true, 8), (52, true, 9), (53, true, 15), (54, true, 15), (55, true, 2), (57, true, 3), (60, true, 4), (61, true, 3), (62, true, 2), (64, true, 16), (65, true, 15), (66, true, 10), (67, true, 23), (68, true, 19), (69, true, 4), (71, true, 5), (72, true, 1), (73, true, 1), (75, true, 1), (76, true, 1), (77, true, 2), (78, true, 1), (79, true, 1), (82, true, 1), (83, true, 1), (85, true, 1), (86, true, 2), (87, true, 1), (90, true, 5), (92, true, 1), (93, true, 3), (94, true, 1), (95, true, 5), (96, true, 1), (97, true, 10), (98, true, 9), (100, true, 47), (101, false, 19)])
    (bcert := [(108, false, 2), (116, false, 2), (1126, false, 5), (1134, false, 5), (1142, false, 5), (1158, false, 5), (1190, false, 5), (1222, false, 4), (1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1257, false, 4), (1260, false, 5), (1261, false, 1), (1268, false, 5), (1272, false, 4), (1284, false, 5), (1285, false, 2), (1286, false, 5), (1288, false, 1), (1289, false, 1), (1292, false, 4), (1293, false, 1), (1300, false, 4), (1316, false, 5), (1317, false, 1), (1318, false, 5), (1324, false, 5), (1325, false, 1), (1332, false, 4), (1348, false, 4), (1349, false, 1), (1350, false, 4), (1356, false, 4), (1357, false, 1), (1364, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
