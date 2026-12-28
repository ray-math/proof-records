import ProofLab.Erdos1011N41S10A5L5R509J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J101t2_sparse1)
    (cert := [(0, true, 577), (1, true, 220), (2, true, 220), (3, true, 220), (4, true, 22), (6, true, 440), (7, true, 440), (8, true, 440), (11, true, 440), (12, true, 153), (13, true, 153), (15, true, 137), (16, true, 79), (17, true, 58), (18, true, 137), (19, true, 153), (21, true, 137), (22, true, 137), (24, true, 137), (27, true, 29), (28, true, 108), (29, true, 137), (30, true, 108), (31, true, 29), (34, true, 137), (35, true, 137), (36, true, 137), (38, true, 137), (40, true, 153), (41, true, 137), (42, true, 87), (43, true, 50), (44, true, 71), (45, true, 29), (47, true, 37), (48, true, 137), (49, true, 108), (50, true, 29), (53, true, 137), (54, true, 29), (55, true, 108), (58, true, 137), (61, true, 137), (63, true, 137), (66, true, 137), (68, true, 58), (69, true, 79), (70, true, 137), (72, true, 137), (73, true, 137), (77, true, 137), (78, true, 137), (81, true, 137), (83, true, 440), (84, true, 153), (85, true, 402), (86, true, 207), (87, true, 424), (88, true, 5331), (89, true, 1033), (90, true, 137), (93, true, 137), (94, true, 137), (95, true, 137), (96, true, 137), (97, true, 137), (98, true, 137), (100, true, 440), (101, true, 440), (102, true, 137), (103, true, 137), (104, true, 137), (105, true, 153), (106, true, 424), (107, true, 185), (108, true, 424), (109, true, 440), (110, true, 440), (111, true, 306), (112, true, 306), (113, true, 137), (114, true, 137), (115, true, 137), (116, true, 137), (117, true, 137), (118, true, 137), (119, true, 137), (120, true, 137), (121, true, 153), (122, true, 424), (123, true, 185), (124, true, 424), (125, true, 306), (126, true, 306), (127, true, 137), (129, true, 137), (130, true, 137), (131, true, 137), (132, true, 137), (133, true, 137), (134, true, 137), (135, true, 137), (136, true, 306), (137, true, 51), (138, true, 51), (139, true, 51), (140, true, 153), (141, true, 137), (142, true, 137), (143, true, 137), (144, true, 153), (145, true, 287), (146, true, 577), (147, true, 577), (148, true, 577), (149, true, 577), (150, true, 577), (151, true, 440), (152, true, 137), (153, true, 440), (156, false, 5484), (158, true, 880)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J101t2_sparse1)
    (cert := [(0, true, 310), (1, true, 121), (2, true, 121), (3, true, 121), (5, true, 45), (6, true, 242), (8, true, 242), (9, true, 80), (10, true, 117), (11, true, 242), (12, true, 81), (13, true, 81), (14, true, 48), (15, true, 20), (17, true, 68), (18, true, 68), (19, true, 81), (20, true, 68), (23, true, 68), (25, true, 68), (26, true, 68), (29, true, 68), (30, true, 68), (32, true, 8), (33, true, 26), (34, true, 34), (35, true, 68), (37, true, 68), (39, true, 68), (40, true, 81), (41, true, 68), (43, true, 68), (46, true, 68), (48, true, 68), (50, true, 68), (51, true, 11), (52, true, 57), (56, true, 68), (57, true, 68), (59, true, 41), (60, true, 27), (62, true, 68), (64, true, 30), (65, true, 38), (67, true, 68), (70, true, 68), (71, true, 68), (74, true, 30), (75, true, 38), (76, true, 68), (79, true, 68), (80, true, 26), (82, true, 42), (83, true, 242), (84, true, 81), (85, true, 229), (86, true, 107), (87, true, 229), (88, true, 2700), (89, true, 565), (90, true, 68), (91, true, 242), (92, true, 253), (93, true, 68), (94, true, 68), (95, true, 68), (96, true, 68), (97, true, 68), (98, true, 68), (99, true, 242), (101, true, 242), (102, true, 68), (103, true, 68), (104, true, 68), (105, true, 81), (106, true, 229), (107, true, 107), (108, true, 229), (111, true, 162), (112, true, 162), (113, true, 68), (114, true, 68), (115, true, 68), (116, true, 68), (117, true, 68), (118, true, 68), (119, true, 68), (120, true, 68), (121, true, 81), (122, true, 229), (123, true, 96), (124, true, 240), (125, true, 162), (126, true, 162), (127, true, 68), (128, true, 11), (129, true, 68), (130, true, 68), (131, true, 68), (132, true, 68), (133, true, 68), (134, true, 68), (135, true, 68), (136, true, 162), (137, true, 27), (138, true, 27), (139, true, 27), (140, true, 81), (141, true, 68), (142, true, 68), (143, true, 68), (144, true, 81), (145, true, 161), (146, true, 310), (147, true, 310), (148, true, 310), (149, true, 310), (150, true, 310), (151, true, 242), (152, true, 68), (153, true, 242), (155, false, 11), (156, false, 2781), (157, true, 495)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
