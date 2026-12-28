import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse24)
    (cert := [(0, true, 1740), (1, true, 510), (2, true, 1650), (3, true, 1650), (4, true, 1230), (5, true, 1208), (6, true, 1380), (7, true, 1650), (8, true, 12550), (9, true, 90), (10, true, 90), (11, true, 90), (12, true, 532), (13, true, 90), (14, true, 60), (15, true, 30), (16, true, 90), (18, true, 90), (19, true, 90), (20, true, 90), (21, true, 825), (23, true, 90), (25, true, 532), (26, true, 90), (27, true, 90), (28, true, 90), (29, true, 825), (30, true, 90), (31, true, 825), (33, true, 90), (34, true, 90), (35, true, 532), (36, true, 532), (37, true, 90), (39, true, 532), (41, true, 90), (43, true, 532), (45, true, 2182), (46, true, 90), (47, true, 90), (48, true, 90), (49, true, 90), (50, true, 90), (51, true, 90), (52, true, 90), (53, true, 90), (54, true, 90), (55, true, 1380), (56, true, 1740), (57, true, 1650), (58, true, 915), (59, true, 13930), (60, true, 11815), (61, true, 13930), (62, true, 90), (63, true, 10900), (70, true, 90), (71, true, 825), (72, true, 90), (73, true, 532), (74, true, 90), (75, true, 90), (76, true, 90), (77, true, 825), (78, true, 90), (79, true, 825), (80, true, 90), (81, true, 90), (82, true, 532), (83, true, 532), (84, true, 90), (86, true, 532), (87, true, 90), (88, true, 532), (89, true, 1596), (90, true, 586), (91, true, 90), (92, true, 90), (93, true, 90), (94, true, 90), (95, true, 90), (96, true, 90), (97, true, 90), (98, true, 90), (99, true, 90), (100, true, 90), (101, true, 60), (102, true, 30), (103, true, 825), (104, true, 532), (105, true, 532), (106, true, 825), (107, true, 825), (108, true, 825), (109, true, 532), (112, true, 90), (114, true, 532), (116, true, 2182), (118, true, 825), (119, true, 90), (120, true, 90), (121, true, 90), (122, true, 1560), (123, true, 825), (124, true, 90), (125, true, 90), (126, true, 825), (129, true, 180), (130, true, 2205), (131, true, 90), (133, true, 90), (134, true, 532), (135, true, 90), (136, true, 316), (137, true, 54), (138, true, 162), (140, true, 2182), (141, true, 532), (142, true, 54), (143, true, 1650), (144, true, 54), (145, true, 424), (146, true, 90), (147, true, 532), (150, true, 2182), (153, true, 90), (155, true, 2182), (157, true, 90), (158, true, 90), (160, true, 90), (161, true, 90), (162, true, 90), (163, true, 90), (164, true, 532), (165, true, 293), (166, true, 1740), (167, true, 1740), (168, true, 3120), (169, true, 12640), (170, true, 1650), (171, true, 90), (172, false, 1380), (173, true, 43980), (174, false, 10900)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse24_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse24)
    (cert := [(0, true, 1625), (1, true, 700), (2, true, 1550), (3, true, 1550), (4, true, 925), (5, true, 1572), (6, true, 1325), (7, true, 1550), (8, true, 1550), (9, true, 75), (10, true, 75), (11, true, 75), (12, true, 53), (13, true, 75), (15, true, 75), (17, true, 75), (18, true, 75), (19, true, 75), (20, true, 75), (21, true, 775), (22, true, 75), (24, true, 53), (26, true, 75), (27, true, 75), (28, true, 75), (29, true, 775), (30, true, 75), (31, true, 775), (32, true, 75), (34, true, 75), (35, true, 53), (36, true, 53), (37, true, 75), (38, true, 53), (40, true, 75), (42, true, 53), (44, true, 1603), (46, true, 75), (47, true, 75), (48, true, 75), (49, true, 75), (50, true, 75), (51, true, 75), (52, true, 75), (53, true, 75), (54, true, 75), (55, true, 1325), (56, true, 375), (57, true, 1550), (62, true, 75), (64, true, 1550), (65, true, 2875), (66, true, 2950), (67, true, 2875), (68, true, 25), (69, true, 50), (71, true, 775), (72, true, 75), (73, true, 53), (74, true, 75), (75, true, 75), (76, true, 75), (77, true, 775), (78, true, 75), (79, true, 775), (80, true, 75), (81, true, 75), (82, true, 53), (83, true, 53), (84, true, 75), (85, true, 53), (87, true, 75), (88, true, 53), (89, true, 1497), (90, true, 106), (91, true, 75), (92, true, 75), (93, true, 75), (94, true, 75), (95, true, 75), (96, true, 75), (97, true, 75), (98, true, 75), (99, true, 75), (100, true, 75), (102, true, 75), (103, true, 775), (104, true, 53), (105, true, 53), (106, true, 775), (107, true, 775), (108, true, 775), (110, true, 53), (111, true, 75), (113, true, 53), (115, true, 371), (117, true, 1232), (118, true, 775), (119, true, 75), (120, true, 75), (121, true, 75), (122, true, 1475), (123, true, 775), (124, true, 75), (125, true, 75), (126, true, 775), (127, true, 1250), (128, true, 850), (129, true, 150), (131, true, 75), (132, true, 75), (134, true, 53), (135, true, 75), (137, true, 53), (139, true, 1497), (140, true, 106), (141, true, 53), (142, true, 1391), (144, true, 212), (146, true, 75), (148, true, 53), (149, true, 755), (151, true, 848), (152, true, 75), (154, true, 954), (156, true, 649), (157, true, 75), (158, true, 25), (159, true, 50), (160, true, 75), (161, true, 75), (162, true, 75), (163, true, 75), (164, true, 53), (165, true, 722), (166, true, 1625), (167, true, 1625), (168, true, 2950), (169, true, 1625), (170, true, 1550), (171, true, 75), (172, false, 1325), (173, true, 1925), (174, true, 10250)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse24_subset r hr


end ProofLab.Erdos1011N41
