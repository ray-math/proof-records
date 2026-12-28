import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse22)
    (cert := [(2, true, 3), (3, true, 57), (5, true, 57), (6, true, 54), (7, true, 57), (8, true, 57), (9, true, 57), (10, true, 57), (12, true, 3), (13, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 117), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 117), (24, true, 114), (26, true, 3), (30, true, 114), (31, true, 57), (32, true, 57), (33, true, 3), (34, true, 3), (35, true, 117), (36, true, 3), (37, true, 3), (38, true, 117), (40, true, 3), (41, true, 117), (43, true, 117), (44, true, 513), (46, true, 3), (49, true, 3), (50, true, 3), (53, true, 3), (54, true, 33), (55, true, 33), (57, true, 51), (58, true, 114), (59, true, 3), (60, true, 114), (63, true, 114), (64, true, 3), (65, true, 3), (66, true, 117), (68, true, 3), (69, true, 3), (70, true, 54), (72, true, 12), (73, true, 51), (74, true, 3), (75, true, 117), (76, true, 117), (77, true, 114), (80, true, 3), (82, true, 114), (84, true, 114), (85, true, 3), (86, true, 3), (88, true, 42), (89, true, 18), (92, true, 57), (93, true, 3), (94, true, 3), (95, true, 117), (96, true, 3), (97, true, 117), (98, true, 117), (100, true, 3), (101, true, 19), (102, true, 19), (103, true, 133), (104, true, 19), (105, true, 19), (106, true, 19), (107, true, 3), (109, true, 6), (110, true, 57), (111, true, 54), (112, true, 133), (113, true, 76), (114, true, 19), (116, true, 76), (117, true, 133), (118, true, 57), (121, true, 228), (123, true, 114), (124, true, 3), (125, true, 117), (126, true, 117), (127, true, 3), (128, true, 117), (129, true, 117), (130, true, 117), (131, true, 3), (132, true, 54), (133, true, 57), (134, true, 54), (135, true, 57), (136, true, 57), (137, false, 909), (139, false, 1023), (140, true, 57), (141, true, 57), (142, false, 513)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse22_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse22)
    (cert := [(0, true, 266), (1, true, 54), (4, true, 266), (5, true, 212), (6, true, 266), (7, true, 266), (8, true, 266), (9, true, 266), (10, true, 76), (11, true, 54), (13, true, 54), (14, true, 54), (16, true, 54), (17, true, 54), (18, true, 396), (19, true, 54), (20, true, 54), (21, true, 54), (22, true, 54), (23, true, 396), (24, true, 266), (25, true, 76), (27, true, 54), (28, true, 76), (29, true, 266), (31, true, 342), (33, true, 54), (34, true, 54), (35, true, 396), (36, true, 54), (37, true, 54), (38, true, 396), (39, true, 54), (42, true, 396), (43, true, 396), (45, true, 1292), (47, true, 54), (48, true, 52), (49, true, 2), (51, true, 54), (52, true, 54), (54, true, 134), (56, true, 50), (57, true, 212), (58, true, 342), (59, true, 54), (60, true, 114), (61, true, 228), (62, true, 1102), (64, true, 54), (65, true, 54), (66, true, 396), (67, true, 54), (69, true, 54), (70, true, 50), (71, true, 80), (73, true, 266), (74, true, 54), (75, true, 396), (76, true, 396), (78, true, 266), (79, true, 76), (80, true, 54), (81, true, 152), (82, true, 190), (83, true, 266), (84, true, 76), (85, true, 54), (87, true, 54), (88, true, 28), (90, true, 212), (91, true, 156), (93, true, 54), (94, true, 54), (95, true, 396), (96, true, 54), (97, true, 396), (98, true, 396), (99, true, 54), (102, true, 190), (104, true, 266), (105, true, 228), (108, true, 54), (109, true, 130), (110, true, 266), (112, true, 190), (115, true, 494), (117, true, 266), (119, true, 76), (120, true, 684), (122, true, 342), (124, true, 54), (125, true, 396), (126, true, 396), (127, true, 54), (128, true, 396), (129, true, 396), (130, true, 396), (131, true, 54), (132, true, 117), (133, true, 212), (134, true, 266), (135, true, 266), (137, false, 3784), (139, false, 3442), (140, true, 266), (141, true, 266), (142, true, 1292), (143, false, 1444)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse22_subset r hr


end ProofLab.Erdos1011N41
