import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse181

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf362 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1353, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1353, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse181)
    (cert := [(2, true, 90), (3, true, 90), (5, true, 90), (7, true, 90), (8, true, 90), (9, true, 90), (21, true, 90), (22, true, 90), (23, true, 90), (34, true, 36), (39, true, 90), (40, true, 90), (42, true, 90), (44, true, 18), (46, true, 18), (51, true, 36), (55, true, 36), (58, true, 36), (61, true, 270), (69, true, 36), (73, true, 90), (75, true, 90), (76, true, 90), (78, true, 36), (82, true, 36), (86, true, 36), (88, true, 36), (90, true, 30), (92, true, 60), (93, true, 50), (95, true, 40), (96, true, 90), (99, true, 36), (103, true, 36), (107, true, 36), (108, true, 36), (111, true, 100), (112, true, 70), (113, true, 10), (115, true, 36), (116, true, 10), (117, true, 50), (118, true, 10), (119, true, 10), (120, true, 100), (122, true, 10), (123, true, 100), (124, true, 90), (125, true, 90), (126, true, 90), (128, true, 36), (130, true, 36), (132, true, 36), (134, true, 18), (135, true, 18), (138, true, 36), (140, true, 36), (141, true, 9), (142, true, 90), (145, true, 90), (146, true, 90), (147, true, 90), (150, true, 234), (151, true, 90), (154, true, 90), (155, true, 90), (156, false, 180), (157, true, 90), (158, false, 270), (159, false, 234)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse181_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf363 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1285, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1285, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse181)
    (cert := [(0, true, 99), (1, true, 891), (3, true, 1980), (4, true, 99), (6, true, 1287), (7, true, 1980), (8, true, 1980), (9, true, 1980), (10, true, 99), (11, true, 99), (12, true, 99), (13, true, 99), (14, true, 1980), (15, true, 99), (16, true, 99), (17, true, 99), (18, true, 99), (19, true, 99), (20, true, 99), (23, true, 1080), (24, true, 99), (25, true, 99), (26, true, 99), (27, true, 99), (28, true, 99), (29, true, 99), (30, true, 99), (31, true, 99), (32, true, 99), (33, true, 99), (34, true, 1080), (35, true, 99), (36, true, 99), (37, true, 99), (38, true, 1980), (40, true, 1320), (41, true, 660), (42, true, 1980), (43, true, 99), (45, true, 1080), (47, true, 99), (48, true, 99), (49, true, 99), (50, true, 180), (51, true, 900), (52, true, 99), (53, true, 99), (54, true, 99), (55, true, 900), (56, true, 180), (57, true, 540), (59, true, 540), (60, true, 99), (61, true, 8820), (62, true, 99), (63, true, 99), (64, true, 99), (65, true, 99), (66, true, 99), (67, true, 99), (68, true, 99), (69, true, 1080), (70, true, 99), (71, true, 99), (72, true, 99), (73, true, 1980), (74, true, 880), (75, true, 1100), (76, true, 1980), (77, true, 99), (78, true, 1080), (79, true, 99), (80, true, 99), (81, true, 99), (82, true, 1080), (83, true, 99), (84, true, 99), (85, true, 99), (86, true, 1080), (87, true, 1080), (89, true, 99), (91, true, 220), (92, true, 1760), (93, true, 880), (94, true, 1100), (96, true, 693), (97, true, 1287), (98, true, 99), (99, true, 1080), (100, true, 99), (101, true, 99), (102, true, 99), (103, true, 1080), (104, true, 99), (105, true, 99), (106, true, 99), (107, true, 1080), (109, true, 1080), (110, true, 99), (111, true, 2200), (112, true, 220), (114, true, 1540), (115, true, 1080), (117, true, 1320), (120, true, 2200), (121, true, 440), (122, true, 121), (123, true, 2101), (124, true, 3960), (126, true, 1980), (127, true, 99), (128, true, 1080), (129, true, 180), (130, true, 900), (131, true, 99), (132, true, 1080), (133, true, 1080), (136, true, 99), (137, true, 180), (138, true, 900), (139, true, 90), (140, true, 900), (142, true, 1188), (143, true, 2079), (144, true, 2079), (145, true, 792), (146, true, 2079), (147, true, 1980), (148, true, 99), (149, true, 1980), (151, true, 1980), (154, true, 1980), (155, true, 1980), (156, false, 8118), (157, true, 1980), (158, false, 8820), (160, false, 1980)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse181_subset r hr


end ProofLab.Erdos1011N41
