import ProofLab.Erdos1011N41S10A5L7R501J149T4Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t4_sparse8)
    (cert := [(0, true, 33), (2, true, 33), (3, true, 33), (6, true, 33), (8, true, 33), (10, true, 33), (12, true, 15), (13, true, 24), (14, true, 9), (15, true, 9), (16, true, 33), (17, true, 24), (19, true, 11), (23, true, 18), (24, true, 18), (26, true, 11), (28, true, 33), (37, true, 18), (73, true, 22), (75, true, 187), (78, true, 44), (80, true, 18), (84, true, 18), (86, true, 15), (87, true, 17), (88, true, 15), (89, true, 15), (91, true, 3), (92, true, 15), (94, true, 33), (97, true, 18), (98, true, 14), (99, true, 33), (100, true, 15), (102, true, 11), (103, true, 33), (104, true, 33), (105, true, 11), (106, true, 22), (107, true, 22), (108, true, 44), (110, true, 33), (111, true, 11), (112, true, 44), (114, true, 88), (126, true, 13), (127, true, 5), (131, true, 18), (133, true, 19), (136, true, 33), (137, true, 10), (174, true, 18), (176, true, 4), (177, true, 22), (180, true, 33), (185, true, 33), (186, true, 22), (187, false, 187)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t4_sparse8)
    (cert := [(0, true, 2762), (1, true, 110), (4, true, 2826), (5, true, 494), (7, true, 666), (8, true, 2826), (9, true, 18), (11, true, 2566), (13, true, 2566), (14, true, 1606), (16, true, 2242), (17, true, 1220), (18, true, 324), (20, true, 64), (21, true, 260), (22, true, 1251), (24, true, 1251), (25, true, 64), (27, true, 16), (29, true, 64), (30, true, 260), (31, true, 64), (32, true, 260), (33, true, 324), (34, true, 260), (35, true, 64), (36, true, 260), (37, true, 1251), (38, true, 64), (39, true, 260), (40, true, 64), (41, true, 64), (42, true, 260), (43, true, 260), (44, true, 260), (45, true, 260), (46, true, 260), (47, true, 64), (48, true, 260), (49, true, 64), (50, true, 260), (51, true, 324), (52, true, 260), (53, true, 64), (54, true, 260), (55, true, 64), (56, true, 64), (57, true, 260), (58, true, 64), (59, true, 260), (60, true, 324), (61, true, 114), (62, true, 146), (63, true, 260), (64, true, 260), (65, true, 260), (66, true, 260), (67, true, 48), (68, true, 212), (69, true, 260), (70, true, 260), (71, true, 144), (72, true, 116), (73, true, 2486), (74, true, 64), (76, true, 2566), (77, true, 16), (79, true, 324), (80, true, 155), (81, true, 1096), (82, true, 324), (83, true, 836), (84, true, 415), (85, true, 324), (87, true, 2762), (89, true, 991), (90, true, 1251), (93, true, 2566), (94, true, 2566), (95, true, 2770), (96, true, 1195), (97, true, 56), (99, true, 1511), (100, true, 316), (101, true, 1926), (103, true, 16), (104, true, 80), (107, true, 16), (109, true, 16), (110, true, 16), (113, true, 16), (115, true, 2518), (116, true, 260), (117, true, 324), (118, true, 260), (119, true, 260), (120, true, 324), (121, true, 260), (122, true, 218), (123, true, 106), (124, true, 260), (125, true, 324), (127, true, 1251), (128, true, 260), (129, true, 324), (130, true, 1251), (132, true, 324), (134, true, 2456), (135, true, 46), (137, true, 1251), (138, true, 260), (139, true, 324), (140, true, 260), (141, true, 260), (142, true, 324), (143, true, 324), (144, true, 260), (145, true, 324), (146, true, 324), (147, true, 260), (148, true, 260), (149, true, 260), (150, true, 260), (151, true, 260), (152, true, 324), (153, true, 260), (154, true, 260), (155, true, 324), (156, true, 260), (157, true, 324), (158, true, 260), (159, true, 260), (160, true, 324), (161, true, 260), (162, true, 260), (163, true, 260), (164, true, 324), (165, true, 260), (166, true, 260), (167, true, 260), (168, true, 178), (169, true, 82), (170, true, 260), (171, true, 260), (172, true, 260), (173, true, 260), (174, true, 8), (175, true, 1243), (177, true, 2762), (178, true, 2746), (179, true, 2826), (180, true, 2826), (181, true, 2502), (182, true, 260), (183, true, 64), (184, false, 260), (185, true, 7902), (186, true, 2486), (187, true, 2566)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
