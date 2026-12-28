import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse14)
    (cert := [(0, true, 408), (1, true, 240), (2, true, 216), (4, true, 747), (5, true, 204), (6, true, 312), (7, true, 84), (8, true, 24), (9, true, 432), (10, true, 12), (11, true, 216), (12, true, 987), (14, true, 72), (15, true, 432), (16, true, 336), (17, true, 204), (19, true, 24), (20, true, 24), (21, true, 24), (22, true, 24), (23, true, 24), (24, true, 204), (25, true, 204), (26, true, 24), (27, true, 204), (28, true, 24), (29, true, 24), (30, true, 204), (31, true, 24), (32, true, 24), (33, true, 24), (34, true, 24), (35, true, 24), (36, true, 24), (37, true, 24), (38, true, 24), (39, true, 24), (40, true, 344), (43, true, 24), (44, true, 24), (45, true, 24), (46, true, 24), (47, true, 24), (48, true, 24), (49, true, 24), (50, true, 24), (51, true, 24), (52, true, 24), (53, true, 24), (54, true, 24), (55, true, 432), (56, true, 204), (57, true, 408), (58, true, 204), (59, true, 759), (61, true, 408), (62, true, 24), (63, true, 204), (64, true, 375), (65, true, 759), (66, true, 759), (67, true, 24), (68, true, 204), (70, true, 24), (71, true, 24), (72, true, 24), (73, true, 24), (74, true, 24), (75, true, 24), (76, true, 24), (77, true, 24), (78, true, 24), (80, true, 344), (81, true, 24), (82, true, 24), (83, true, 24), (84, true, 24), (85, true, 24), (86, true, 24), (87, true, 24), (88, true, 24), (89, true, 24), (90, true, 24), (91, true, 24), (92, true, 24), (93, true, 498), (94, true, 114), (95, true, 612), (96, true, 261), (97, true, 147), (98, true, 24), (99, true, 88), (100, true, 256), (102, true, 555), (103, true, 57), (105, true, 408), (106, true, 24), (107, true, 24), (109, true, 408), (110, true, 555), (112, true, 612), (115, true, 228), (116, true, 24), (117, true, 24), (118, true, 216), (119, true, 128), (121, true, 24), (122, true, 24), (123, true, 24), (125, true, 280), (126, true, 64), (127, true, 24), (128, true, 192), (129, true, 152), (131, true, 24), (132, true, 24), (133, true, 24), (134, true, 24), (135, true, 24), (136, true, 24), (137, true, 24), (138, true, 140), (139, true, 64), (140, true, 408), (141, true, 408), (142, true, 432), (143, true, 432), (144, true, 408), (145, true, 24), (146, true, 432), (147, true, 408), (148, false, 432), (149, false, 759), (150, false, 432), (151, true, 759), (152, true, 1893), (153, false, 24), (154, false, 408), (155, true, 408)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse14_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse14)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 89), (6, true, 16), (7, true, 12), (9, true, 16), (11, true, 16), (12, true, 105), (13, true, 16), (15, true, 16), (16, true, 16), (18, true, 24), (24, true, 20), (25, true, 20), (27, true, 20), (30, true, 20), (40, true, 16), (41, true, 16), (42, true, 8), (55, true, 16), (56, true, 20), (57, true, 16), (58, true, 20), (59, true, 85), (60, true, 144), (63, true, 20), (64, true, 61), (65, true, 85), (66, true, 85), (69, true, 20), (79, true, 40), (93, true, 60), (95, true, 60), (96, true, 25), (97, true, 15), (101, true, 40), (102, true, 60), (104, true, 25), (105, true, 15), (108, true, 10), (109, true, 30), (110, true, 89), (111, true, 4), (113, true, 64), (114, true, 4), (115, true, 16), (118, true, 16), (119, true, 8), (120, true, 16), (124, true, 40), (130, true, 40), (138, true, 20), (140, true, 16), (142, true, 16), (144, true, 16), (146, true, 16), (147, true, 16), (148, false, 40), (149, false, 109), (150, false, 40), (151, true, 85), (152, true, 231), (155, false, 144)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse14_subset r hr


end ProofLab.Erdos1011N41
