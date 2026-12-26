import ProofLab.Erdos1011SparseS10A5L9B2R471J85T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l9_R471J85t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 471 85 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 471 85 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l9_R471J85t3_sparse0)
    (cert := [(3, true, 1), (6, true, 1), (7, true, 1), (9, true, 1), (18, true, 1), (20, true, 1), (21, true, 3), (25, true, 1), (26, true, 1), (27, true, 1), (29, true, 1), (42, true, 27), (45, true, 4), (50, true, 1), (51, true, 2), (52, true, 1), (53, true, 1), (55, true, 3), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 4), (63, true, 3), (64, true, 1), (65, true, 4), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 8), (84, true, 1), (85, true, 1), (86, true, 1), (87, true, 1), (93, true, 1), (94, true, 1), (95, true, 1), (96, true, 1), (103, true, 2), (138, false, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l9_R471J85t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l9_R471J85t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 471 85 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 471 85 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l9_R471J85t3_sparse0)
    (cert := [(0, true, 36922), (1, true, 634), (2, true, 10298), (4, true, 41172), (5, true, 17112), (6, true, 13920), (7, true, 26016), (8, true, 7892), (10, true, 4250), (11, true, 16954), (12, true, 29226), (13, true, 7846), (14, true, 8500), (15, true, 41172), (16, true, 17516), (17, true, 41172), (18, true, 30266), (19, true, 41172), (20, true, 34516), (21, true, 802), (22, true, 2406), (23, true, 15534), (24, true, 1844), (28, true, 11946), (30, true, 4250), (31, true, 4250), (32, true, 4250), (33, true, 2406), (34, true, 15534), (35, true, 6656), (36, true, 4812), (37, true, 15534), (38, true, 6656), (39, true, 4250), (40, true, 4250), (41, true, 6656), (43, true, 30266), (44, true, 15534), (46, true, 11946), (47, true, 562), (48, true, 15534), (49, true, 562), (50, true, 16758), (53, true, 12226), (54, true, 2126), (58, true, 23232), (59, true, 23370), (61, true, 11946), (62, true, 16196), (66, true, 11946), (69, true, 11946), (72, true, 30266), (73, true, 6374), (74, true, 6374), (75, true, 2406), (76, true, 138), (77, true, 15396), (78, true, 2406), (79, true, 2406), (80, true, 15534), (81, true, 562), (82, true, 562), (83, true, 4812), (84, true, 138), (86, true, 7698), (87, true, 38766), (88, true, 2406), (89, true, 15534), (90, true, 2406), (91, true, 15534), (92, true, 4812), (94, true, 14732), (95, true, 30266), (96, true, 1604), (97, true, 2406), (98, true, 4250), (99, true, 4250), (100, true, 2406), (101, true, 5973), (102, true, 9561), (104, true, 36922), (105, true, 36922), (106, true, 41172), (107, true, 30266), (108, true, 4250), (109, true, 2406), (110, true, 1844), (111, true, 2406), (112, true, 4812), (113, true, 4250), (114, true, 4250), (115, true, 562), (116, true, 562), (117, true, 4812), (118, true, 2406), (119, true, 4250), (120, true, 2406), (121, true, 2406), (122, true, 2406), (123, true, 562), (124, true, 562), (125, true, 4812), (126, true, 2406), (127, true, 2406), (128, true, 4812), (129, true, 2406), (130, true, 4250), (131, true, 4250), (132, true, 2406), (133, true, 1844), (134, true, 2406), (135, true, 4250), (136, true, 2406), (137, true, 4250), (138, true, 30266)])
    (bcert := [(1132, false, 2406), (1133, false, 2406), (1134, false, 2406), (1156, false, 1844), (1157, false, 1844), (1158, false, 1844), (1160, false, 1844), (1196, false, 2406), (1198, false, 2406), (1260, false, 2406), (1261, false, 2406), (1262, false, 2406), (1284, false, 1844), (1285, false, 1844), (1286, false, 1844), (1288, false, 1844), (1388, false, 2406), (1390, false, 2406), (1412, false, 1844), (1414, false, 1844), (1636, false, 4250), (1637, false, 4250), (1638, false, 4250), (1640, false, 4250), (1644, false, 2406), (1646, false, 2406), (1652, false, 4250), (1654, false, 1844), (1656, false, 4250), (1668, false, 1844), (1670, false, 1844), (1700, false, 4250), (1702, false, 1844), (1704, false, 4250), (1716, false, 4250), (1718, false, 1844), (1720, false, 4250), (1764, false, 4250), (1765, false, 1844), (1766, false, 4250), (1768, false, 1844), (1772, false, 2406), (1774, false, 2406), (1780, false, 1844), (1782, false, 1844), (1784, false, 1844), (1796, false, 1844), (1798, false, 1844), (1892, false, 4250), (1894, false, 4250), (1900, false, 2406), (1902, false, 2406), (1924, false, 1844), (1926, false, 1844)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l9_R471J85t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

