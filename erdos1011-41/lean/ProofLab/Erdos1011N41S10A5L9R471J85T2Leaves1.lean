import ProofLab.Erdos1011N41S10A5L9R471J85T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t2_sparse1)
    (cert := [(0, true, 637), (1, true, 143), (2, true, 147), (3, true, 478), (5, true, 441), (6, true, 20), (7, true, 539), (10, true, 637), (12, true, 190), (13, true, 147), (14, true, 592), (16, true, 12), (17, true, 539), (19, true, 486), (20, true, 1395), (21, true, 159), (22, true, 153), (24, true, 98), (25, true, 306), (26, true, 147), (27, true, 98), (28, true, 147), (30, true, 153), (31, true, 147), (32, true, 4), (33, true, 98), (34, true, 298), (35, true, 188), (37, true, 153), (39, true, 1150), (40, true, 49), (41, true, 49), (42, true, 3430), (43, true, 153), (44, true, 306), (45, true, 80), (46, true, 73), (47, true, 306), (49, true, 388), (51, true, 459), (52, true, 306), (53, true, 306), (54, true, 45), (55, true, 306), (56, true, 147), (57, true, 12), (58, true, 147), (62, true, 612), (70, true, 153), (71, true, 82), (72, true, 135), (74, true, 153), (75, true, 127), (76, true, 127), (77, true, 127), (78, true, 276), (79, true, 62), (80, true, 23), (81, true, 98), (82, true, 233), (85, true, 153), (87, true, 153), (88, true, 233), (89, true, 385), (91, true, 74), (94, true, 45), (95, true, 45), (97, true, 153), (98, true, 637), (99, true, 233), (100, true, 1689), (101, true, 147), (102, true, 302), (103, true, 151), (104, true, 188), (105, true, 82), (106, true, 45), (107, true, 82), (108, true, 135), (109, true, 127), (110, true, 127), (111, true, 127), (112, true, 233), (113, true, 233), (114, true, 45), (115, true, 45), (116, true, 106), (117, true, 151), (118, true, 45), (119, true, 151), (120, true, 98), (121, true, 45), (122, true, 37), (123, true, 159), (124, true, 298), (125, false, 1150), (126, false, 3430)])
    (bcert := [(1132, false, 196), (1133, false, 196), (1134, false, 196), (1156, false, 151), (1157, false, 151), (1158, false, 151), (1160, false, 151), (1161, false, 151), (1164, false, 45), (1166, false, 45), (1196, false, 196), (1197, false, 98), (1260, false, 196), (1262, false, 196), (1284, false, 151), (1286, false, 151), (1292, false, 45), (1294, false, 45), (1388, false, 196), (1390, false, 196), (1412, false, 151), (1414, false, 151), (1420, false, 45), (1422, false, 45), (1636, false, 257), (1637, false, 257), (1638, false, 257), (1640, false, 257), (1641, false, 257), (1644, false, 151), (1645, false, 114), (1646, false, 151), (1652, false, 257), (1653, false, 257), (1654, false, 98), (1656, false, 257), (1657, false, 257), (1668, false, 106), (1669, false, 24), (1670, false, 106), (1672, false, 24), (1673, false, 24), (1700, false, 257), (1701, false, 159), (1702, false, 98), (1704, false, 159), (1705, false, 159), (1708, false, 114), (1709, false, 16), (1716, false, 159), (1717, false, 159), (1720, false, 159), (1721, false, 159), (1764, false, 257), (1765, false, 24), (1766, false, 257), (1768, false, 24), (1769, false, 24), (1772, false, 151), (1774, false, 151), (1780, false, 24), (1781, false, 24), (1784, false, 24), (1785, false, 24), (1796, false, 106), (1798, false, 106), (1892, false, 257), (1894, false, 257), (1900, false, 151), (1902, false, 151), (1924, false, 106), (1926, false, 106), (1956, false, 98), (1958, false, 98)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t2_sparse1)
    (cert := [(1, true, 2), (4, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (13, true, 2), (14, true, 85), (15, true, 2), (18, true, 2), (19, true, 2), (20, true, 4), (21, true, 20), (23, true, 22), (29, true, 22), (36, true, 18), (37, true, 2), (38, true, 2), (39, true, 2), (43, true, 22), (46, true, 22), (48, true, 149), (50, true, 44), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 4), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 22), (73, true, 20), (74, true, 2), (79, true, 21), (80, true, 23), (83, true, 22), (84, true, 22), (86, true, 20), (87, true, 2), (90, true, 44), (92, true, 2), (93, true, 20), (96, true, 11), (101, true, 2), (125, false, 2), (127, false, 149)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
