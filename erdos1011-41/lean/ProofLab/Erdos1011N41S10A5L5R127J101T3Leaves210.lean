import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse210

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf420 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse210)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (18, true, 72), (19, true, 54), (32, true, 126), (36, true, 198), (37, true, 198), (38, true, 198), (42, true, 126), (46, true, 126), (50, true, 126), (53, true, 126), (56, true, 198), (57, true, 198), (66, true, 126), (70, true, 198), (71, true, 66), (72, true, 132), (74, true, 198), (76, true, 54), (78, true, 72), (82, true, 126), (88, true, 126), (90, true, 126), (92, true, 88), (93, true, 110), (94, true, 88), (95, true, 110), (96, true, 198), (100, true, 126), (104, true, 36), (106, true, 90), (111, true, 126), (112, true, 126), (115, true, 22), (116, true, 132), (117, true, 220), (118, true, 22), (119, true, 18), (121, true, 108), (122, true, 154), (123, true, 22), (124, true, 220), (125, true, 22), (126, true, 220), (127, true, 396), (128, true, 198), (131, true, 126), (134, true, 126), (137, true, 36), (139, true, 18), (140, true, 72), (141, true, 126), (145, true, 126), (147, true, 27), (148, true, 72), (151, true, 198), (152, true, 198), (153, true, 198), (154, true, 198), (157, true, 198), (159, true, 198), (160, false, 396), (161, true, 198), (162, false, 1062), (163, true, 198), (164, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse210_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf421 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1285, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1285, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse210)
    (cert := [(0, true, 2079), (1, true, 1089), (2, true, 1089), (3, true, 99), (4, true, 1980), (5, true, 1980), (6, true, 1980), (7, true, 99), (8, true, 99), (9, true, 99), (10, true, 99), (11, true, 1980), (12, true, 99), (13, true, 99), (14, true, 99), (15, true, 99), (16, true, 99), (17, true, 99), (18, true, 540), (19, true, 720), (20, true, 99), (21, true, 99), (22, true, 99), (23, true, 99), (24, true, 99), (25, true, 99), (26, true, 99), (27, true, 99), (28, true, 99), (29, true, 99), (30, true, 720), (31, true, 540), (33, true, 99), (34, true, 99), (35, true, 99), (36, true, 1980), (37, true, 1980), (38, true, 1980), (39, true, 99), (40, true, 180), (41, true, 1080), (43, true, 99), (44, true, 99), (45, true, 99), (46, true, 1260), (47, true, 99), (48, true, 99), (49, true, 99), (51, true, 1260), (52, true, 1260), (54, true, 99), (55, true, 10620), (58, true, 99), (59, true, 99), (60, true, 99), (61, true, 99), (62, true, 99), (63, true, 99), (64, true, 99), (65, true, 1260), (67, true, 99), (68, true, 99), (69, true, 99), (70, true, 1980), (71, true, 660), (72, true, 1320), (73, true, 1980), (75, true, 99), (77, true, 1260), (79, true, 99), (80, true, 99), (81, true, 99), (83, true, 1260), (84, true, 99), (85, true, 99), (86, true, 99), (87, true, 1260), (89, true, 1260), (91, true, 99), (92, true, 880), (93, true, 1100), (94, true, 880), (95, true, 1100), (96, true, 1287), (97, true, 693), (98, true, 99), (99, true, 1260), (101, true, 99), (102, true, 99), (103, true, 99), (105, true, 1260), (107, true, 99), (108, true, 99), (109, true, 99), (110, true, 1260), (113, true, 1260), (114, true, 99), (115, true, 220), (116, true, 1320), (117, true, 2200), (118, true, 220), (120, true, 1260), (122, true, 1540), (123, true, 220), (124, true, 2200), (125, true, 121), (126, true, 2101), (127, true, 3960), (128, true, 1980), (129, true, 99), (130, true, 1260), (132, true, 360), (133, true, 180), (135, true, 720), (136, true, 99), (138, true, 1260), (142, true, 540), (143, true, 720), (144, true, 99), (146, true, 1260), (147, true, 270), (148, true, 720), (149, true, 990), (150, true, 990), (151, true, 2079), (152, true, 2079), (153, true, 2079), (154, true, 1980), (155, true, 99), (156, true, 1980), (157, true, 1980), (159, true, 1980), (160, false, 8118), (161, true, 1980), (162, true, 1980), (163, false, 10620), (164, false, 1980)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse210_subset r hr


end ProofLab.Erdos1011N41
