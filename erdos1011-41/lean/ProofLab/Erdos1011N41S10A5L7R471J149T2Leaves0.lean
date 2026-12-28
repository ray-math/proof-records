import ProofLab.Erdos1011N41S10A5L7R471J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t2_sparse0)
    (cert := [(6, true, 18), (8, true, 18), (24, true, 4), (25, true, 14), (46, true, 54), (48, true, 4), (49, true, 14), (51, true, 18), (53, true, 14), (55, true, 22), (58, true, 18), (59, true, 18), (62, true, 18), (71, true, 18), (74, true, 18), (82, true, 18), (86, true, 8), (87, true, 10), (91, true, 20), (92, true, 4), (93, true, 12), (94, true, 22), (95, true, 8), (96, true, 22), (97, true, 8), (98, true, 2), (118, true, 9), (181, false, 18), (182, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R471J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t2_sparse0)
    (cert := [(0, true, 324), (1, true, 720), (2, true, 198), (3, true, 396), (4, true, 594), (5, true, 594), (6, true, 2772), (7, true, 396), (9, true, 1702), (10, true, 1268), (11, true, 72), (12, true, 54), (13, true, 198), (14, true, 396), (15, true, 396), (16, true, 396), (17, true, 126), (18, true, 54), (19, true, 72), (20, true, 396), (21, true, 396), (22, true, 396), (23, true, 396), (24, true, 1268), (25, true, 1702), (26, true, 126), (27, true, 126), (28, true, 36), (29, true, 90), (30, true, 54), (31, true, 72), (32, true, 396), (33, true, 396), (34, true, 198), (35, true, 396), (36, true, 396), (37, true, 396), (38, true, 396), (39, true, 396), (40, true, 54), (41, true, 72), (42, true, 126), (43, true, 126), (44, true, 72), (45, true, 54), (47, true, 15444), (48, true, 1702), (49, true, 1268), (50, true, 8514), (51, true, 2970), (52, true, 792), (54, true, 236), (55, true, 434), (56, true, 1504), (57, true, 3766), (58, true, 4536), (59, true, 2970), (60, true, 126), (61, true, 198), (63, true, 990), (64, true, 198), (65, true, 1782), (66, true, 1584), (67, true, 396), (68, true, 198), (69, true, 198), (70, true, 3366), (72, true, 198), (73, true, 3366), (75, true, 198), (76, true, 126), (77, true, 126), (78, true, 126), (79, true, 126), (80, true, 6534), (81, true, 198), (83, true, 2970), (84, true, 198), (85, true, 198), (87, true, 2970), (88, true, 198), (89, true, 396), (90, true, 434), (92, true, 3408), (93, true, 2098), (94, true, 982), (96, true, 1702), (99, true, 2250), (100, true, 126), (101, true, 126), (102, true, 126), (103, true, 126), (104, true, 198), (105, true, 198), (106, true, 198), (107, true, 198), (108, true, 198), (109, true, 396), (110, true, 198), (111, true, 198), (112, true, 198), (113, true, 126), (114, true, 126), (115, true, 126), (116, true, 126), (117, true, 126), (118, true, 1485), (119, true, 324), (120, true, 324), (121, true, 720), (122, true, 720), (123, true, 198), (124, true, 198), (125, true, 396), (126, true, 198), (127, true, 396), (128, true, 396), (129, true, 396), (130, true, 396), (131, true, 198), (132, true, 396), (133, true, 396), (134, true, 396), (135, true, 198), (136, true, 396), (137, true, 126), (138, true, 198), (139, true, 198), (140, true, 396), (141, true, 198), (142, true, 198), (143, true, 396), (144, true, 198), (145, true, 396), (146, true, 198), (147, true, 126), (148, true, 126), (149, true, 126), (150, true, 126), (151, true, 198), (152, true, 198), (153, true, 198), (154, true, 198), (155, true, 396), (156, true, 126), (157, true, 126), (158, true, 126), (159, true, 126), (160, true, 198), (161, true, 198), (162, true, 198), (163, true, 198), (164, true, 198), (165, true, 396), (166, true, 198), (167, true, 198), (168, true, 198), (169, true, 126), (170, true, 126), (171, true, 126), (172, true, 126), (173, true, 126), (174, true, 198), (175, true, 126), (176, true, 198), (177, true, 198), (178, false, 8514), (179, false, 990), (180, false, 396), (181, false, 4536), (182, true, 15444), (183, false, 1782), (184, false, 126), (185, false, 126), (186, false, 6534)])
    (bcert := [(1132, false, 198), (1133, false, 198), (1134, false, 198), (1196, false, 198), (1198, false, 198), (1260, false, 198), (1262, false, 198), (1324, false, 72), (1326, false, 72), (1388, false, 198), (1389, false, 198), (1390, false, 198), (1452, false, 198), (1454, false, 198), (1516, false, 198), (1518, false, 198), (1580, false, 72), (1582, false, 72), (1636, false, 198), (1637, false, 198), (1638, false, 198), (1640, false, 198), (1644, false, 198), (1645, false, 198), (1646, false, 198), (1652, false, 198), (1656, false, 198), (1700, false, 198), (1704, false, 72), (1716, false, 72), (1720, false, 72), (1764, false, 198), (1768, false, 198), (1780, false, 198), (1784, false, 198), (1828, false, 72), (1832, false, 72), (1844, false, 72), (1848, false, 72), (1892, false, 198), (1893, false, 198), (1894, false, 198), (1900, false, 198), (1901, false, 198), (1902, false, 198)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R471J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
