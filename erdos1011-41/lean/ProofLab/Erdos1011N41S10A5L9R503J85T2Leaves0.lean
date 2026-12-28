import ProofLab.Erdos1011N41S10A5L9R503J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R503J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 503 85 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 503 85 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R503J85t2_sparse0)
    (cert := [(2, true, 2), (3, true, 3), (4, true, 1), (5, true, 1), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 1), (10, true, 3), (11, true, 1), (14, true, 1), (15, true, 1), (16, true, 3), (20, true, 3), (22, true, 2), (23, true, 1), (24, true, 14), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 2), (34, true, 4), (49, true, 96), (52, true, 4), (53, true, 4), (55, true, 18), (57, true, 4), (59, true, 4), (61, true, 18), (62, true, 4), (63, true, 10), (64, true, 4), (65, true, 18), (66, true, 4), (67, true, 2), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 36), (76, true, 4), (78, true, 4), (86, true, 4), (87, true, 4), (88, true, 4), (105, true, 9), (130, false, 96)])
    (bcert := [(622, false, 10), (652, false, 10), (748, false, 10), (876, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R503J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R503J85t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 503 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 503 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R503J85t2_sparse0)
    (cert := [(0, true, 318), (1, true, 102), (12, true, 294), (13, true, 18), (16, true, 138), (17, true, 6), (18, true, 307), (19, true, 96), (20, true, 96), (21, true, 192), (23, true, 227), (24, true, 276), (25, true, 114), (26, true, 18), (27, true, 114), (28, true, 49), (29, true, 29), (35, true, 18), (36, true, 114), (37, true, 60), (38, true, 42), (39, true, 60), (40, true, 18), (41, true, 114), (42, true, 138), (43, true, 138), (44, true, 42), (45, true, 109), (46, true, 69), (47, true, 69), (48, true, 138), (50, true, 138), (51, true, 114), (52, true, 222), (53, true, 222), (54, true, 84), (56, true, 114), (57, true, 222), (58, true, 84), (59, true, 222), (60, true, 228), (62, true, 89), (72, true, 138), (73, true, 138), (74, true, 138), (75, true, 114), (76, true, 138), (77, true, 168), (78, true, 222), (79, true, 228), (80, true, 84), (81, true, 144), (82, true, 6), (83, true, 108), (84, true, 1927), (85, true, 91), (88, true, 528), (89, true, 228), (90, true, 49), (91, true, 49), (92, true, 91), (93, true, 91), (94, true, 228), (95, true, 114), (96, true, 49), (97, true, 49), (98, true, 91), (99, true, 109), (100, true, 109), (101, true, 49), (102, true, 49), (103, true, 91), (104, true, 114), (106, true, 93), (107, true, 276), (108, true, 247), (109, true, 265), (110, true, 138), (111, true, 49), (112, true, 129), (113, true, 49), (114, true, 20), (115, true, 20), (116, true, 89), (117, true, 42), (118, true, 42), (119, true, 42), (120, true, 42), (121, true, 60), (122, true, 60), (123, true, 42), (124, true, 89), (125, true, 40), (126, true, 60), (127, true, 29), (128, true, 42), (129, true, 18), (130, true, 138), (131, false, 2041)])
    (bcert := [(1132, false, 40), (1133, false, 40), (1134, false, 40), (1164, false, 40), (1165, false, 40), (1166, false, 40), (1196, false, 40), (1198, false, 40), (1260, false, 40), (1261, false, 40), (1262, false, 40), (1292, false, 40), (1293, false, 40), (1294, false, 40), (1388, false, 40), (1390, false, 40), (1420, false, 40), (1422, false, 40), (1636, false, 89), (1637, false, 89), (1638, false, 89), (1640, false, 89), (1641, false, 71), (1652, false, 89), (1653, false, 29), (1654, false, 89), (1656, false, 47), (1657, false, 29), (1668, false, 89), (1669, false, 89), (1670, false, 89), (1672, false, 89), (1673, false, 71), (1700, false, 89), (1702, false, 89), (1704, false, 18), (1716, false, 60), (1718, false, 60), (1720, false, 18), (1764, false, 89), (1765, false, 89), (1766, false, 89), (1768, false, 89), (1769, false, 71), (1780, false, 89), (1781, false, 29), (1782, false, 89), (1784, false, 47), (1785, false, 29), (1796, false, 89), (1797, false, 89), (1798, false, 89), (1800, false, 89), (1801, false, 71), (1892, false, 89), (1894, false, 89), (1924, false, 89), (1926, false, 89), (1956, false, 29), (1958, false, 29)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R503J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
