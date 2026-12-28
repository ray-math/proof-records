import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse23)
    (cert := [(0, true, 266), (1, true, 266), (2, true, 266), (7, true, 266), (8, true, 266), (9, true, 266), (10, true, 76), (12, true, 54), (13, true, 54), (15, true, 54), (16, true, 54), (17, true, 54), (18, true, 396), (19, true, 54), (21, true, 54), (22, true, 54), (23, true, 54), (24, true, 396), (25, true, 266), (26, true, 76), (29, true, 54), (31, true, 266), (32, true, 76), (34, true, 342), (36, true, 54), (37, true, 54), (38, true, 396), (39, true, 54), (40, true, 54), (41, true, 396), (42, true, 54), (44, true, 396), (45, true, 396), (48, true, 54), (50, true, 54), (52, true, 54), (53, true, 54), (56, true, 130), (57, true, 266), (58, true, 76), (59, true, 266), (61, true, 54), (62, true, 76), (63, true, 266), (64, true, 266), (65, true, 1368), (66, true, 54), (67, true, 54), (68, true, 396), (70, true, 54), (72, true, 54), (74, true, 266), (76, true, 26), (77, true, 104), (78, true, 54), (79, true, 396), (80, true, 396), (81, true, 342), (82, true, 54), (85, true, 342), (86, true, 1102), (89, true, 54), (91, true, 26), (92, true, 28), (93, true, 50), (94, true, 2), (95, true, 186), (96, true, 158), (97, true, 54), (98, true, 54), (99, true, 396), (100, true, 54), (101, true, 396), (102, true, 396), (103, true, 54), (105, true, 190), (106, true, 114), (109, true, 380), (111, true, 54), (112, true, 264), (113, true, 132), (114, true, 190), (117, true, 190), (119, true, 304), (120, true, 266), (121, true, 76), (122, true, 684), (124, true, 342), (125, true, 54), (126, true, 396), (127, true, 396), (128, true, 54), (129, true, 396), (130, true, 396), (131, true, 396), (132, true, 54), (133, true, 117), (137, true, 266), (138, true, 266), (139, true, 212), (140, true, 266), (141, false, 3388), (143, false, 3838), (144, true, 266), (145, true, 266), (147, true, 1292), (148, false, 1444)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse23_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse23)
    (cert := [(1, true, 2), (2, true, 6), (3, true, 1), (4, true, 7), (5, true, 7), (6, true, 5), (7, true, 7), (8, true, 7), (9, true, 7), (10, true, 1), (11, true, 1), (12, true, 7), (13, true, 8), (14, true, 1), (15, true, 7), (16, true, 8), (17, true, 8), (18, true, 16), (19, true, 7), (20, true, 1), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 16), (27, true, 4), (28, true, 6), (29, true, 2), (30, true, 4), (33, true, 3), (35, true, 1), (36, true, 8), (37, true, 8), (38, true, 16), (39, true, 8), (40, true, 8), (41, true, 16), (42, true, 8), (43, true, 16), (45, true, 16), (46, true, 121), (47, true, 8), (49, true, 8), (51, true, 8), (53, true, 7), (54, true, 1), (55, true, 16), (58, true, 4), (60, true, 8), (63, true, 4), (64, true, 4), (66, true, 8), (67, true, 8), (68, true, 16), (69, true, 8), (71, true, 2), (73, true, 6), (75, true, 16), (78, true, 8), (79, true, 16), (80, true, 16), (81, true, 4), (83, true, 8), (84, true, 3), (85, true, 1), (87, true, 2), (88, true, 2), (90, true, 8), (91, true, 1), (92, true, 7), (94, true, 16), (97, true, 8), (98, true, 8), (99, true, 16), (100, true, 8), (101, true, 16), (102, true, 16), (104, true, 8), (105, true, 2), (106, true, 3), (107, true, 2), (108, true, 5), (110, true, 3), (111, true, 5), (112, true, 16), (114, true, 3), (115, true, 4), (116, true, 3), (118, true, 2), (122, true, 5), (123, true, 7), (125, true, 8), (126, true, 16), (127, true, 16), (128, true, 8), (129, true, 16), (130, true, 16), (131, true, 16), (134, true, 4), (135, true, 7), (136, true, 5), (137, true, 7), (138, true, 7), (140, true, 6), (141, false, 182), (143, false, 240), (144, true, 7), (145, true, 7), (149, false, 121)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse23_subset r hr


end ProofLab.Erdos1011N41
