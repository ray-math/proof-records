import ProofLab.Erdos1011N41S10A5L7R501J149T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t3_sparse1)
    (cert := [(0, true, 1740), (2, true, 1392), (6, true, 168), (9, true, 3048), (12, true, 2616), (13, true, 288), (15, true, 2904), (16, true, 1608), (17, true, 1896), (18, true, 48), (20, true, 1008), (21, true, 1452), (22, true, 144), (23, true, 1873), (24, true, 1175), (25, true, 698), (26, true, 1308), (28, true, 3048), (29, true, 144), (30, true, 144), (31, true, 144), (32, true, 144), (33, true, 144), (34, true, 1873), (35, true, 144), (36, true, 144), (37, true, 144), (38, true, 144), (39, true, 144), (40, true, 144), (41, true, 144), (42, true, 144), (43, true, 144), (44, true, 144), (45, true, 144), (46, true, 144), (47, true, 144), (48, true, 144), (49, true, 144), (50, true, 144), (51, true, 120), (52, true, 24), (53, true, 144), (54, true, 144), (55, true, 144), (56, true, 144), (57, true, 144), (58, true, 144), (59, true, 2904), (60, true, 18876), (64, true, 4356), (66, true, 144), (67, true, 842), (68, true, 1031), (69, true, 144), (70, true, 144), (71, true, 1873), (72, true, 144), (73, true, 1519), (74, true, 189), (75, true, 1617), (76, true, 2904), (78, true, 1873), (80, true, 1873), (83, true, 1529), (86, true, 477), (87, true, 1175), (88, true, 3048), (89, true, 4356), (91, true, 2904), (92, true, 1452), (93, true, 1452), (94, true, 1452), (95, true, 1452), (96, true, 2904), (97, true, 1452), (98, true, 2904), (99, true, 1452), (100, true, 4356), (102, true, 8712), (105, true, 144), (106, true, 144), (107, true, 144), (108, true, 144), (109, true, 144), (110, true, 144), (111, true, 144), (112, true, 144), (113, true, 144), (114, true, 863), (115, true, 1010), (117, true, 144), (118, true, 144), (119, true, 1873), (121, true, 144), (122, true, 421), (123, true, 2904), (124, true, 2904), (125, true, 144), (126, true, 144), (127, true, 144), (128, true, 144), (129, true, 144), (131, true, 144), (132, true, 144), (133, true, 144), (134, true, 72), (135, true, 72), (138, true, 144), (140, true, 144), (141, true, 144), (142, true, 144), (143, true, 144), (144, true, 144), (145, true, 144), (146, true, 144), (147, true, 144), (148, true, 144), (149, true, 144), (150, true, 144), (151, true, 144), (152, true, 144), (153, true, 144), (154, true, 144), (155, true, 144), (156, true, 144), (157, true, 144), (158, true, 144), (159, true, 144), (160, true, 144), (161, true, 144), (162, true, 144), (163, true, 144), (164, true, 144), (166, true, 1873), (168, true, 305), (169, true, 3048), (171, true, 3048), (172, true, 3048), (173, true, 2904), (174, true, 144), (175, true, 2904), (177, false, 18876)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t3_sparse1)
    (cert := [(0, true, 2), (1, true, 118), (2, true, 120), (3, true, 120), (4, true, 70), (5, true, 46), (7, true, 50), (8, true, 50), (9, true, 50), (10, true, 74), (11, true, 120), (12, true, 120), (14, true, 120), (15, true, 120), (16, true, 120), (17, true, 85), (18, true, 65), (19, true, 35), (20, true, 35), (23, true, 70), (24, true, 70), (27, true, 24), (34, true, 70), (59, true, 120), (61, true, 120), (62, true, 100), (63, true, 100), (65, true, 24), (68, true, 70), (71, true, 70), (77, true, 190), (79, true, 70), (81, true, 20), (82, true, 50), (84, true, 50), (85, true, 20), (86, true, 120), (90, true, 24), (91, true, 2), (92, true, 22), (94, true, 24), (96, true, 24), (99, true, 24), (101, true, 24), (103, true, 48), (104, true, 96), (116, true, 70), (120, true, 70), (124, true, 190), (130, true, 220), (136, true, 10), (137, true, 10), (139, true, 20), (165, true, 10), (166, true, 2), (167, true, 48), (169, true, 96), (170, true, 120), (172, true, 120), (173, true, 120), (175, true, 120), (176, true, 200), (177, true, 120), (179, false, 220)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
