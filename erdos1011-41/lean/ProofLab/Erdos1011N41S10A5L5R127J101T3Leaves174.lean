import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse174

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf348 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse174)
    (cert := [(1, true, 36), (2, true, 36), (4, true, 36), (5, true, 36), (6, true, 36), (7, true, 36), (8, true, 18), (19, true, 36), (20, true, 18), (31, true, 54), (35, true, 54), (36, true, 54), (37, true, 36), (38, true, 18), (40, true, 54), (44, true, 36), (45, true, 18), (49, true, 54), (50, true, 54), (52, true, 342), (54, true, 162), (62, true, 54), (68, true, 54), (69, true, 54), (70, true, 54), (72, true, 54), (77, true, 54), (83, true, 54), (84, true, 18), (85, true, 36), (87, true, 6), (88, true, 48), (89, true, 40), (90, true, 14), (91, true, 18), (92, true, 36), (94, true, 54), (99, true, 54), (104, true, 54), (105, true, 54), (107, true, 44), (108, true, 56), (109, true, 8), (111, true, 54), (113, true, 8), (114, true, 22), (115, true, 8), (116, true, 8), (117, true, 62), (118, true, 26), (119, true, 62), (120, true, 18), (121, true, 108), (122, true, 54), (124, true, 54), (125, true, 54), (128, true, 54), (130, true, 18), (131, true, 36), (133, true, 54), (134, true, 27), (136, true, 36), (139, true, 36), (140, true, 36), (141, true, 36), (143, true, 36), (144, false, 18), (146, true, 36), (147, false, 504), (148, true, 36), (149, true, 36), (150, false, 162), (151, false, 342)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse174_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf349 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse174)
    (cert := [(0, true, 198), (1, true, 792), (2, true, 2574), (3, true, 198), (4, true, 792), (5, true, 2574), (6, true, 2574), (7, true, 2574), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 198), (13, true, 198), (14, true, 198), (15, true, 198), (16, true, 198), (17, true, 198), (18, true, 198), (20, true, 1404), (21, true, 198), (22, true, 198), (23, true, 198), (24, true, 198), (25, true, 198), (26, true, 198), (27, true, 198), (28, true, 198), (29, true, 198), (30, true, 198), (31, true, 1404), (32, true, 198), (33, true, 198), (34, true, 198), (35, true, 2574), (36, true, 2574), (37, true, 1188), (38, true, 1386), (39, true, 198), (40, true, 1404), (41, true, 198), (42, true, 198), (43, true, 198), (45, true, 1404), (46, true, 198), (47, true, 198), (48, true, 198), (49, true, 1404), (50, true, 1404), (51, true, 198), (53, true, 2574), (54, true, 11286), (55, true, 198), (56, true, 198), (57, true, 198), (58, true, 198), (59, true, 198), (60, true, 198), (61, true, 198), (63, true, 1170), (64, true, 234), (65, true, 198), (66, true, 198), (67, true, 198), (68, true, 2574), (69, true, 2574), (70, true, 2574), (71, true, 198), (73, true, 1404), (74, true, 198), (75, true, 198), (76, true, 198), (78, true, 1404), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 1404), (84, true, 468), (85, true, 936), (86, true, 198), (87, true, 858), (88, true, 1716), (89, true, 1430), (90, true, 1144), (92, true, 2574), (93, true, 198), (94, true, 1404), (95, true, 198), (96, true, 198), (97, true, 198), (98, true, 1170), (100, true, 234), (101, true, 198), (102, true, 198), (103, true, 198), (104, true, 1404), (105, true, 1404), (106, true, 198), (107, true, 2860), (108, true, 2002), (109, true, 286), (110, true, 1170), (112, true, 234), (113, true, 286), (114, true, 1430), (115, true, 286), (116, true, 286), (117, true, 2860), (118, true, 88), (119, true, 2662), (121, true, 5148), (122, true, 2574), (123, true, 198), (124, true, 1404), (125, true, 1404), (126, true, 198), (127, true, 1404), (129, true, 468), (130, true, 936), (132, true, 198), (133, true, 1404), (134, true, 117), (135, true, 1170), (136, true, 2772), (137, true, 1980), (138, true, 1980), (139, true, 2772), (140, true, 2772), (141, true, 2574), (142, true, 198), (143, true, 2574), (146, true, 2574), (147, false, 13644), (148, true, 2574), (149, true, 2574), (150, false, 11286), (151, true, 2574)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse174_subset r hr


end ProofLab.Erdos1011N41
