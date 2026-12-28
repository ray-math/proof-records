import ProofLab.Erdos1011N41S9A5L7R255J149T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t3_sparse5)
    (cert := [(0, true, 1278), (1, true, 4806), (3, true, 3070), (5, true, 7008), (7, true, 2354), (9, true, 1844), (10, true, 3222), (11, true, 5934), (12, true, 1074), (14, true, 6650), (16, true, 4502), (17, true, 5934), (18, true, 358), (19, true, 716), (20, true, 358), (21, true, 358), (22, true, 510), (23, true, 564), (24, true, 2302), (28, true, 5576), (29, true, 5576), (30, true, 358), (31, true, 18312), (33, true, 1432), (34, true, 1432), (35, true, 1432), (36, true, 358), (37, true, 1790), (38, true, 358), (39, true, 5934), (40, true, 3328), (41, true, 3328), (43, true, 1438), (45, true, 358), (46, true, 2302), (47, true, 3328), (49, true, 540), (50, true, 898), (52, true, 1168), (53, true, 270), (54, true, 358), (57, true, 1438), (58, true, 3328), (60, true, 1438), (61, true, 716), (63, true, 1438), (65, true, 628), (66, true, 810), (67, true, 716), (68, true, 716), (69, true, 358), (71, true, 2302), (72, true, 358), (73, true, 358), (74, true, 358), (77, true, 2302), (78, true, 1074), (79, true, 2302), (82, true, 3274), (83, true, 3274), (84, true, 972), (85, true, 358), (86, true, 412), (87, true, 358), (88, true, 358), (89, true, 358), (90, true, 716), (91, true, 1432), (92, true, 716), (93, true, 1432), (94, true, 1432), (95, true, 716), (96, true, 1432), (98, true, 1128), (99, true, 412), (100, true, 307), (102, true, 1890), (103, true, 6292), (104, true, 6650), (105, true, 7008), (106, true, 5934), (107, true, 5218), (108, true, 358), (109, true, 358), (110, true, 358), (111, true, 716), (112, true, 716), (113, true, 716), (114, true, 358), (115, true, 358), (116, true, 358), (117, true, 358), (118, true, 1074), (119, true, 358), (120, true, 358), (121, true, 358), (122, true, 358), (123, true, 716), (124, true, 1432), (125, true, 716), (126, true, 1432), (127, true, 1432), (128, true, 716), (129, true, 1432), (130, true, 716), (131, true, 358), (132, true, 358), (133, true, 358), (134, true, 358), (135, true, 358), (137, true, 11152), (138, false, 18312), (139, true, 5934)])
    (bcert := [(1380, false, 358), (1381, false, 358), (1382, false, 358), (1384, false, 358), (1385, false, 358), (1388, false, 358), (1390, false, 358), (1396, false, 358), (1412, false, 358), (1444, false, 358), (1508, false, 358), (1509, false, 358), (1512, false, 358), (1513, false, 358)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t3_sparse5)
    (cert := [(0, true, 30), (1, true, 19), (2, true, 9), (4, true, 30), (5, true, 19), (6, true, 21), (7, true, 5), (8, true, 21), (9, true, 9), (12, true, 14), (13, true, 9), (15, true, 21), (17, true, 30), (25, true, 9), (26, true, 9), (27, true, 30), (28, true, 30), (32, true, 30), (40, true, 23), (41, true, 23), (42, true, 11), (44, true, 5), (46, true, 18), (47, true, 23), (48, true, 2), (49, true, 7), (50, true, 7), (51, true, 16), (55, true, 14), (56, true, 2), (58, true, 23), (59, true, 16), (62, true, 16), (64, true, 9), (66, true, 7), (70, true, 18), (75, true, 12), (76, true, 6), (79, true, 12), (80, true, 6), (81, true, 18), (84, true, 30), (86, true, 11), (97, true, 11), (99, true, 8), (101, true, 3), (102, true, 4), (104, true, 21), (107, true, 30), (136, true, 30), (137, true, 30), (138, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
