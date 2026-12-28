import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse121

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf242 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse121)
    (cert := [(0, true, 2772), (1, true, 198), (2, true, 594), (3, true, 990), (5, true, 2574), (6, true, 2574), (7, true, 2574), (8, true, 198), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 198), (13, true, 198), (14, true, 198), (15, true, 198), (16, true, 198), (17, true, 198), (18, true, 2106), (19, true, 198), (20, true, 198), (21, true, 198), (22, true, 198), (23, true, 198), (24, true, 198), (25, true, 198), (26, true, 198), (27, true, 198), (28, true, 198), (29, true, 2106), (30, true, 198), (31, true, 198), (32, true, 198), (33, true, 2574), (35, true, 2574), (36, true, 1188), (37, true, 1386), (38, true, 198), (39, true, 468), (41, true, 1638), (42, true, 198), (43, true, 198), (44, true, 198), (45, true, 2106), (46, true, 198), (47, true, 198), (48, true, 198), (49, true, 2106), (50, true, 2106), (51, true, 198), (52, true, 2574), (53, true, 13860), (55, true, 198), (56, true, 198), (57, true, 198), (58, true, 198), (59, true, 198), (60, true, 198), (61, true, 198), (62, true, 702), (64, true, 1404), (65, true, 198), (66, true, 198), (67, true, 198), (68, true, 2574), (69, true, 2574), (71, true, 2574), (72, true, 198), (73, true, 2106), (75, true, 198), (76, true, 198), (77, true, 198), (78, true, 468), (79, true, 468), (80, true, 1170), (83, true, 198), (84, true, 198), (85, true, 198), (87, true, 2106), (89, true, 468), (90, true, 468), (91, true, 1170), (92, true, 198), (93, true, 2574), (95, true, 858), (96, true, 1716), (98, true, 2574), (99, true, 198), (102, true, 2106), (104, true, 198), (105, true, 198), (106, true, 198), (107, true, 2106), (108, true, 198), (109, true, 198), (110, true, 198), (111, true, 2106), (112, true, 2106), (113, true, 198), (114, true, 286), (115, true, 286), (116, true, 2860), (117, true, 286), (118, true, 286), (119, true, 1144), (121, true, 2106), (122, true, 2860), (123, true, 2002), (124, true, 286), (126, true, 88), (127, true, 2662), (130, true, 5148), (132, true, 2574), (133, true, 198), (134, true, 2106), (136, true, 936), (137, true, 702), (138, true, 468), (139, true, 198), (140, true, 2106), (141, true, 2106), (142, true, 198), (143, true, 2106), (144, true, 819), (145, true, 468), (146, true, 2772), (147, true, 2772), (148, true, 2178), (149, true, 1782), (150, true, 2772), (151, true, 2574), (152, true, 198), (153, false, 20664), (154, true, 2574), (155, true, 2574), (156, true, 2574), (157, true, 2574), (158, false, 13860)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse121_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf243 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse121)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (18, true, 18), (29, true, 18), (33, true, 22), (34, true, 22), (36, true, 22), (39, true, 2), (40, true, 8), (41, true, 8), (45, true, 18), (49, true, 18), (50, true, 18), (52, true, 22), (54, true, 88), (63, true, 10), (64, true, 8), (68, true, 22), (69, true, 22), (70, true, 66), (73, true, 4), (74, true, 14), (81, true, 4), (82, true, 14), (86, true, 18), (88, true, 18), (94, true, 22), (96, true, 22), (97, true, 22), (100, true, 2), (101, true, 4), (103, true, 12), (107, true, 18), (111, true, 18), (112, true, 18), (117, true, 22), (118, true, 22), (120, true, 18), (122, true, 22), (125, true, 22), (128, true, 22), (129, true, 44), (131, true, 22), (135, true, 18), (136, true, 14), (138, true, 4), (140, true, 18), (141, true, 18), (143, true, 18), (144, true, 7), (145, true, 4), (146, true, 22), (147, true, 22), (149, true, 22), (150, true, 22), (151, true, 22), (153, false, 180), (154, true, 22), (155, true, 22), (156, true, 22), (157, true, 22), (158, true, 88), (159, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse121_subset r hr


end ProofLab.Erdos1011N41
