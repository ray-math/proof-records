import ProofLab.Erdos1011N41S9A5L7R255J149T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t2_sparse2)
    (cert := [(0, true, 422), (1, true, 116), (3, true, 470), (4, true, 126), (5, true, 52), (7, true, 328), (10, true, 412), (11, true, 364), (13, true, 48), (14, true, 58), (15, true, 48), (16, true, 174), (17, true, 16), (21, true, 1434), (23, true, 190), (24, true, 58), (25, true, 142), (26, true, 190), (27, true, 58), (28, true, 248), (29, true, 58), (30, true, 48), (31, true, 222), (32, true, 364), (33, true, 48), (34, true, 48), (35, true, 48), (37, true, 258), (38, true, 174), (39, true, 258), (40, true, 174), (42, true, 38), (43, true, 136), (44, true, 174), (46, true, 174), (47, true, 118), (48, true, 56), (50, true, 76), (51, true, 98), (54, true, 174), (55, true, 174), (56, true, 174), (57, true, 116), (58, true, 58), (59, true, 58), (60, true, 116), (61, true, 26), (63, true, 84), (69, true, 174), (70, true, 36), (71, true, 142), (72, true, 36), (73, true, 94), (76, true, 142), (77, true, 36), (78, true, 142), (79, true, 36), (80, true, 26), (81, true, 26), (82, true, 26), (83, true, 26), (87, true, 87), (89, true, 280), (90, true, 280), (91, true, 328), (92, true, 470), (93, true, 174), (94, true, 106), (95, true, 26), (96, true, 84), (97, true, 36), (98, true, 142), (99, true, 36), (100, true, 94), (101, true, 142), (102, true, 36), (103, true, 142), (104, true, 36), (105, true, 26), (106, true, 26), (107, true, 26), (108, true, 26), (109, true, 48), (110, true, 58), (111, true, 84), (112, true, 58), (113, true, 48), (114, false, 1434), (115, true, 258), (116, true, 258), (117, true, 586), (118, true, 174)])
    (bcert := [(1380, false, 106), (1381, false, 106), (1382, false, 106), (1384, false, 106), (1385, false, 58), (1388, false, 106), (1389, false, 106), (1390, false, 106), (1396, false, 106), (1398, false, 22), (1400, false, 48), (1412, false, 106), (1413, false, 48), (1414, false, 106), (1416, false, 48), (1420, false, 106), (1421, false, 48), (1422, false, 106), (1444, false, 106), (1446, false, 22), (1452, false, 22), (1454, false, 22), (1460, false, 58), (1508, false, 106), (1510, false, 22), (1512, false, 48), (1516, false, 22), (1518, false, 22), (1524, false, 106), (1526, false, 22), (1528, false, 48), (1572, false, 58), (1588, false, 58)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t2_sparse2)
    (cert := [(2, true, 9), (6, true, 9), (8, true, 9), (9, true, 9), (10, true, 3), (11, true, 9), (12, true, 13), (18, true, 9), (19, true, 4), (20, true, 9), (22, true, 9), (36, true, 106), (38, true, 9), (40, true, 9), (41, true, 6), (45, true, 22), (46, true, 9), (47, true, 6), (49, true, 6), (52, true, 3), (53, true, 3), (55, true, 9), (56, true, 6), (57, true, 6), (59, true, 3), (60, true, 3), (62, true, 22), (64, true, 22), (65, true, 9), (66, true, 9), (67, true, 4), (68, true, 44), (74, true, 9), (75, true, 5), (84, true, 9), (85, true, 5), (86, true, 3), (88, true, 8), (90, true, 5), (93, true, 9), (114, true, 9), (115, false, 106)])
    (bcert := [(358, false, 5), (364, false, 5), (388, false, 5), (420, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
