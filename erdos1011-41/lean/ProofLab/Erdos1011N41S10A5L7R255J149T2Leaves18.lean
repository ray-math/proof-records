import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse18)
    (cert := [(0, true, 762), (2, true, 330), (4, true, 330), (5, true, 708), (6, true, 276), (8, true, 156), (10, true, 162), (12, true, 762), (13, true, 1239), (15, true, 708), (16, true, 546), (17, true, 54), (18, true, 54), (19, true, 54), (20, true, 54), (21, true, 54), (22, true, 54), (23, true, 30), (24, true, 24), (25, true, 54), (26, true, 54), (27, true, 354), (28, true, 354), (29, true, 54), (30, true, 354), (31, true, 54), (32, true, 54), (33, true, 54), (34, true, 54), (35, true, 354), (36, true, 54), (37, true, 54), (38, true, 54), (39, true, 54), (40, true, 118), (41, true, 472), (42, true, 54), (43, true, 54), (44, true, 54), (45, true, 54), (46, true, 54), (47, true, 54), (48, true, 54), (49, true, 54), (50, true, 54), (51, true, 48), (52, true, 6), (53, true, 54), (54, true, 708), (55, true, 354), (56, true, 354), (57, true, 708), (58, true, 54), (59, true, 354), (60, true, 54), (61, true, 54), (62, true, 54), (63, true, 54), (64, true, 354), (65, true, 708), (66, true, 708), (67, true, 408), (68, true, 54), (69, true, 54), (70, true, 54), (71, true, 54), (72, true, 590), (73, true, 54), (74, true, 54), (75, true, 54), (76, true, 54), (77, true, 54), (78, true, 54), (79, true, 54), (80, true, 54), (81, true, 54), (82, true, 54), (83, true, 12), (84, true, 42), (85, true, 354), (86, true, 354), (87, true, 354), (88, true, 939), (89, true, 123), (90, true, 546), (91, true, 162), (92, true, 54), (93, true, 590), (95, true, 885), (96, true, 177), (97, true, 54), (98, true, 708), (99, true, 531), (102, true, 54), (104, true, 408), (106, true, 654), (107, true, 762), (109, true, 393), (112, true, 354), (113, true, 54), (114, true, 54), (115, true, 590), (117, true, 54), (118, true, 118), (119, true, 236), (121, true, 236), (122, true, 54), (124, true, 472), (125, true, 118), (126, true, 54), (127, true, 54), (128, true, 54), (129, true, 54), (130, true, 54), (131, true, 54), (132, true, 236), (133, true, 118), (135, true, 432), (136, true, 762), (137, true, 762), (138, true, 762), (139, true, 708), (140, true, 54), (141, true, 708), (143, false, 708), (144, false, 354), (145, true, 447), (146, false, 54), (147, false, 54), (148, true, 1824), (150, false, 1239), (151, true, 708)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(908, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse18)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 6), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 8), (14, true, 2), (15, true, 2), (16, true, 2), (41, true, 1), (54, true, 2), (55, true, 8), (65, true, 2), (66, true, 2), (72, true, 1), (85, true, 2), (88, true, 2), (94, true, 1), (95, true, 2), (100, true, 6), (101, true, 8), (103, true, 6), (105, true, 2), (107, true, 2), (108, true, 6), (109, true, 8), (110, true, 2), (111, true, 8), (116, true, 1), (120, true, 1), (123, true, 1), (134, true, 1), (135, true, 2), (136, true, 2), (137, true, 2), (139, true, 2), (141, true, 2), (144, false, 6), (145, true, 26), (148, true, 4), (149, true, 8), (150, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse18_subset r hr


end ProofLab.Erdos1011N41
