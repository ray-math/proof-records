import ProofLab.Erdos1011N41S9A5L7R255J149T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t3_sparse2)
    (cert := [(0, true, 5843), (2, true, 8556), (3, true, 1272), (5, true, 9156), (7, true, 7668), (9, true, 6240), (11, true, 1656), (12, true, 1488), (13, true, 828), (14, true, 1656), (15, true, 600), (16, true, 1657), (21, true, 27607), (23, true, 1656), (24, true, 2088), (25, true, 1656), (26, true, 1488), (27, true, 3144), (28, true, 2088), (30, true, 828), (31, true, 6240), (32, true, 6240), (33, true, 1428), (34, true, 300), (35, true, 1128), (36, true, 828), (38, true, 5412), (39, true, 3810), (40, true, 3810), (41, true, 3036), (43, true, 1657), (44, true, 3810), (45, true, 1260), (46, true, 2760), (47, true, 276), (48, true, 2088), (49, true, 2076), (50, true, 840), (51, true, 882), (52, true, 2154), (53, true, 12), (54, true, 1248), (55, true, 3036), (56, true, 3810), (57, true, 6672), (58, true, 4518), (59, true, 2862), (60, true, 3036), (61, true, 3036), (62, true, 828), (64, true, 1657), (65, true, 600), (66, true, 1428), (67, true, 600), (69, true, 1657), (71, true, 1657), (76, true, 2927), (77, true, 2044), (78, true, 1270), (79, true, 2088), (80, true, 2916), (81, true, 2088), (82, true, 2088), (85, true, 3799), (86, true, 2088), (87, true, 2916), (88, true, 2088), (89, true, 828), (90, true, 1428), (91, true, 1428), (92, true, 828), (93, true, 883), (95, true, 883), (96, true, 635), (98, true, 774), (99, true, 7500), (100, true, 7500), (101, true, 9156), (102, true, 9156), (103, true, 4584), (104, true, 1260), (105, true, 828), (106, true, 828), (107, true, 1656), (108, true, 828), (109, true, 600), (110, true, 1428), (111, true, 600), (112, true, 828), (113, true, 1656), (114, true, 828), (115, true, 828), (116, true, 1656), (117, true, 828), (118, true, 1656), (119, true, 828), (120, true, 828), (121, true, 1428), (122, true, 1428), (123, true, 828), (124, true, 828), (125, true, 228), (126, true, 600), (127, true, 828), (128, true, 828), (129, false, 27607), (130, true, 12480), (131, true, 11016), (132, true, 5412)])
    (bcert := [(1380, false, 828), (1381, false, 828), (1382, false, 828), (1384, false, 828), (1388, false, 828), (1389, false, 228), (1390, false, 828), (1396, false, 828), (1400, false, 828), (1412, false, 828), (1414, false, 828), (1420, false, 828), (1422, false, 828), (1444, false, 828), (1508, false, 828), (1512, false, 828), (1524, false, 828), (1528, false, 828)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t3_sparse2)
    (cert := [(1, true, 4), (3, true, 4), (4, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 14), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 2), (22, true, 4), (29, true, 13), (37, true, 91), (39, true, 4), (40, true, 4), (42, true, 18), (44, true, 4), (56, true, 4), (63, true, 18), (68, true, 18), (70, true, 4), (71, true, 4), (72, true, 2), (73, true, 4), (74, true, 4), (75, true, 36), (83, true, 4), (84, true, 5), (94, true, 9), (97, true, 9), (103, true, 4), (129, true, 4), (131, false, 13), (132, false, 91)])
    (bcert := [(358, false, 5), (364, false, 5), (388, false, 5), (420, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
