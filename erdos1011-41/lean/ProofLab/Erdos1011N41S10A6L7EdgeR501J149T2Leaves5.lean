import ProofLab.Erdos1011N41S10A6L7EdgeR501J149T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse5)
    (cert := [(0, true, 42), (1, true, 144), (2, true, 12), (3, true, 132), (4, true, 186), (5, true, 144), (6, true, 183), (7, true, 130), (8, true, 156), (9, true, 147), (10, true, 54), (11, true, 144), (12, true, 144), (13, true, 192), (14, true, 186), (15, true, 42), (16, true, 30), (17, true, 72), (18, true, 42), (19, true, 42), (20, true, 72), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 14), (25, true, 14), (26, true, 14), (27, true, 39), (28, true, 42), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 3), (34, true, 42), (35, true, 42), (38, true, 144), (39, true, 72), (40, true, 144), (41, true, 144), (42, true, 186), (43, true, 72), (44, true, 54), (45, true, 162), (46, true, 72), (47, true, 72), (48, true, 144), (49, true, 72), (50, true, 48), (51, true, 144), (52, true, 42), (53, true, 42), (54, true, 72), (55, true, 72), (56, true, 114), (57, true, 60), (58, true, 42), (59, true, 42), (60, true, 18), (61, true, 24), (62, true, 72), (63, true, 183), (64, true, 186), (65, true, 186), (66, true, 183), (67, true, 132), (68, true, 42), (69, true, 42), (70, true, 42), (71, true, 42), (72, true, 42), (73, true, 42), (74, true, 42), (75, true, 42), (76, true, 42), (77, true, 42), (78, true, 39), (79, true, 3), (80, true, 144), (81, false, 42), (82, false, 48), (83, false, 42), (86, false, 42), (88, false, 42), (89, true, 474)])
    (bcert := [(1126, false, 42), (1142, false, 42), (1158, false, 42), (1190, false, 42), (1206, false, 3), (1254, false, 42), (1270, false, 39), (1286, false, 42), (1382, false, 42), (1398, false, 42), (1414, false, 42), (1446, false, 42), (1462, false, 3), (1510, false, 42), (1526, false, 39), (1542, false, 42), (1636, false, 42), (1637, false, 42), (1638, false, 42), (1640, false, 42), (1641, false, 42), (1652, false, 42), (1653, false, 39), (1654, false, 42), (1656, false, 39), (1657, false, 39), (1668, false, 42), (1669, false, 42), (1670, false, 42), (1672, false, 42), (1673, false, 42), (1700, false, 42), (1702, false, 42), (1716, false, 3), (1718, false, 3), (1764, false, 42), (1765, false, 42), (1766, false, 42), (1768, false, 42), (1769, false, 42), (1780, false, 39), (1781, false, 39), (1782, false, 39), (1784, false, 39), (1785, false, 39), (1796, false, 42), (1797, false, 42), (1798, false, 42), (1800, false, 42), (1801, false, 42), (1892, false, 42), (1893, false, 42), (1894, false, 42), (1896, false, 42), (1897, false, 42), (1908, false, 42), (1909, false, 39), (1910, false, 42), (1912, false, 39), (1913, false, 39), (1924, false, 42), (1925, false, 42), (1926, false, 42), (1928, false, 42), (1929, false, 42), (1956, false, 42), (1958, false, 42), (1972, false, 3), (1974, false, 3), (2020, false, 42), (2021, false, 42), (2022, false, 42), (2024, false, 42), (2025, false, 42), (2036, false, 39), (2037, false, 39), (2038, false, 39), (2040, false, 39), (2041, false, 39), (2052, false, 42), (2053, false, 42), (2054, false, 42), (2056, false, 42), (2057, false, 42)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse5)
    (cert := [(12, true, 1), (33, true, 1), (36, true, 1), (37, true, 1), (81, false, 1), (88, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
