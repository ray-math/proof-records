import ProofLab.Erdos1011N41S10A5L9R471J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t2_sparse0)
    (cert := [(1, true, 2), (2, true, 2), (5, true, 2), (8, true, 2), (10, true, 2), (14, true, 2), (15, true, 2), (16, true, 4), (17, true, 2), (19, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (29, true, 2), (30, true, 2), (32, true, 16), (34, true, 4), (37, true, 38), (39, true, 2), (40, true, 2), (41, true, 6), (43, true, 2), (44, true, 2), (46, true, 4), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (54, true, 6), (57, true, 4), (58, true, 2), (59, true, 6), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 12), (70, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 4), (79, true, 10), (80, true, 2), (82, true, 1), (85, true, 2), (100, false, 16), (101, false, 38)])
    (bcert := [(654, false, 10), (748, false, 4), (772, false, 2), (780, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t2_sparse0)
    (cert := [(0, true, 110), (3, true, 20), (4, true, 24), (6, true, 110), (7, true, 10), (8, true, 80), (9, true, 40), (11, true, 80), (12, true, 87), (13, true, 70), (15, true, 93), (16, true, 40), (18, true, 80), (20, true, 36), (21, true, 23), (23, true, 8), (25, true, 30), (26, true, 30), (27, true, 20), (28, true, 10), (29, true, 60), (30, true, 20), (31, true, 40), (32, true, 504), (33, true, 17), (34, true, 80), (35, true, 17), (36, true, 40), (38, true, 40), (39, true, 80), (42, true, 8), (43, true, 30), (44, true, 50), (45, true, 8), (49, true, 8), (51, true, 30), (52, true, 20), (53, true, 110), (55, true, 8), (56, true, 4), (58, true, 40), (60, true, 8), (61, true, 8), (65, true, 24), (66, true, 40), (67, true, 24), (68, true, 50), (69, true, 30), (70, true, 80), (71, true, 10), (72, true, 90), (73, true, 60), (74, true, 80), (75, true, 40), (76, true, 40), (77, true, 80), (78, true, 17), (79, true, 160), (81, true, 80), (83, true, 8), (84, true, 32), (86, true, 56), (87, true, 57), (88, true, 49), (89, true, 40), (90, true, 70), (91, true, 36), (92, true, 17), (93, true, 36), (94, true, 17), (95, true, 53), (96, true, 17), (97, true, 17), (98, true, 23), (99, true, 30), (100, false, 504), (101, true, 40)])
    (bcert := [(1132, false, 17), (1133, false, 17), (1134, false, 17), (1156, false, 53), (1157, false, 53), (1158, false, 53), (1160, false, 53), (1161, false, 53), (1196, false, 17), (1198, false, 17), (1260, false, 17), (1261, false, 17), (1262, false, 17), (1284, false, 53), (1285, false, 53), (1286, false, 53), (1288, false, 53), (1289, false, 53), (1388, false, 17), (1390, false, 17), (1412, false, 53), (1414, false, 53), (1636, false, 70), (1637, false, 70), (1638, false, 70), (1640, false, 70), (1641, false, 70), (1644, false, 17), (1645, false, 17), (1646, false, 17), (1652, false, 70), (1653, false, 40), (1654, false, 70), (1656, false, 40), (1657, false, 40), (1668, false, 53), (1669, false, 53), (1670, false, 53), (1672, false, 53), (1673, false, 53), (1700, false, 70), (1701, false, 17), (1702, false, 70), (1704, false, 17), (1705, false, 17), (1708, false, 17), (1710, false, 17), (1716, false, 47), (1717, false, 17), (1718, false, 47), (1720, false, 17), (1721, false, 17), (1764, false, 70), (1765, false, 70), (1766, false, 70), (1768, false, 70), (1769, false, 70), (1772, false, 17), (1773, false, 17), (1774, false, 17), (1780, false, 70), (1781, false, 40), (1782, false, 70), (1784, false, 40), (1785, false, 40), (1796, false, 53), (1797, false, 53), (1798, false, 53), (1800, false, 53), (1801, false, 53), (1892, false, 70), (1894, false, 70), (1900, false, 17), (1902, false, 17), (1908, false, 30), (1910, false, 30), (1924, false, 53), (1926, false, 53), (1956, false, 53), (1958, false, 53), (1972, false, 30), (1974, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
