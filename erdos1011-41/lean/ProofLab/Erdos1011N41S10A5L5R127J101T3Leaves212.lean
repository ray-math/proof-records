import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse212

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf424 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse212)
    (cert := [(0, true, 36), (1, true, 36), (2, true, 36), (5, true, 36), (6, true, 36), (7, true, 36), (18, true, 36), (19, true, 36), (20, true, 36), (32, true, 9), (36, true, 36), (39, true, 36), (40, true, 36), (43, true, 9), (47, true, 9), (53, true, 9), (55, true, 9), (58, true, 36), (68, true, 9), (73, true, 36), (74, true, 12), (75, true, 24), (77, true, 36), (80, true, 9), (84, true, 9), (91, true, 9), (93, true, 9), (95, true, 16), (96, true, 20), (98, true, 16), (99, true, 20), (100, true, 36), (103, true, 9), (107, true, 9), (114, true, 9), (116, true, 9), (118, true, 4), (119, true, 24), (120, true, 40), (121, true, 4), (122, true, 9), (123, true, 28), (124, true, 4), (126, true, 40), (128, true, 4), (129, true, 40), (130, true, 72), (131, true, 36), (133, true, 9), (134, true, 9), (137, true, 9), (139, true, 9), (141, true, 9), (145, true, 9), (146, true, 9), (149, true, 36), (150, true, 36), (151, true, 36), (152, true, 36), (154, true, 99), (155, true, 36), (157, true, 36), (158, false, 72), (159, true, 36), (160, true, 36), (161, true, 36), (162, false, 99)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse212_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf425 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse212)
    (cert := [(0, true, 2079), (2, true, 1089), (3, true, 99), (4, true, 1089), (5, true, 1980), (6, true, 1980), (7, true, 1980), (8, true, 99), (9, true, 99), (10, true, 99), (11, true, 99), (12, true, 99), (13, true, 99), (14, true, 99), (15, true, 99), (16, true, 99), (17, true, 99), (19, true, 1260), (21, true, 99), (22, true, 99), (23, true, 99), (24, true, 99), (25, true, 99), (26, true, 99), (27, true, 99), (28, true, 99), (29, true, 99), (30, true, 99), (31, true, 1260), (33, true, 99), (34, true, 99), (35, true, 99), (37, true, 1980), (38, true, 1980), (40, true, 1980), (41, true, 99), (42, true, 540), (43, true, 720), (44, true, 99), (45, true, 99), (46, true, 99), (48, true, 1260), (49, true, 99), (50, true, 99), (51, true, 99), (52, true, 1260), (54, true, 180), (56, true, 1080), (57, true, 99), (58, true, 1980), (59, true, 10620), (60, true, 99), (61, true, 99), (62, true, 99), (63, true, 99), (64, true, 99), (65, true, 99), (66, true, 99), (67, true, 1260), (69, true, 99), (70, true, 99), (71, true, 99), (72, true, 1980), (75, true, 1980), (76, true, 1980), (78, true, 99), (79, true, 1260), (81, true, 99), (82, true, 99), (83, true, 99), (84, true, 1260), (85, true, 99), (86, true, 99), (87, true, 99), (88, true, 720), (89, true, 180), (90, true, 360), (92, true, 1260), (94, true, 99), (95, true, 660), (96, true, 1320), (97, true, 1100), (99, true, 880), (100, true, 792), (101, true, 1188), (102, true, 99), (103, true, 1260), (104, true, 99), (105, true, 99), (106, true, 99), (108, true, 1260), (109, true, 99), (110, true, 99), (111, true, 99), (112, true, 720), (113, true, 540), (115, true, 1260), (117, true, 99), (118, true, 2200), (119, true, 1540), (120, true, 220), (122, true, 1260), (123, true, 220), (124, true, 1100), (125, true, 220), (126, true, 220), (127, true, 2200), (128, true, 121), (129, true, 2101), (130, true, 3960), (131, true, 1980), (132, true, 99), (133, true, 1260), (135, true, 1260), (136, true, 99), (138, true, 1260), (139, true, 1260), (140, true, 99), (142, true, 540), (143, true, 720), (144, true, 270), (145, true, 720), (147, true, 2079), (148, true, 990), (149, true, 990), (150, true, 2079), (151, true, 2079), (152, true, 1980), (153, true, 99), (155, true, 1980), (157, true, 1980), (158, false, 8118), (159, true, 1980), (160, true, 1980), (161, true, 1980), (163, false, 10620)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse212_subset r hr


end ProofLab.Erdos1011N41
