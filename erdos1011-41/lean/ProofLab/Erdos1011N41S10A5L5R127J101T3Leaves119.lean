import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse119

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf238 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse119)
    (cert := [(0, true, 54), (3, true, 57), (4, true, 57), (6, true, 57), (7, true, 57), (8, true, 57), (9, true, 57), (10, true, 3), (12, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 33), (19, true, 42), (20, true, 42), (21, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 117), (27, true, 114), (28, true, 3), (31, true, 114), (32, true, 57), (33, true, 57), (35, true, 3), (37, true, 3), (39, true, 15), (40, true, 51), (42, true, 51), (43, true, 3), (44, true, 3), (45, true, 117), (46, true, 3), (47, true, 117), (48, true, 117), (49, true, 789), (50, true, 513), (52, true, 3), (53, true, 3), (54, true, 3), (56, true, 3), (57, true, 117), (58, true, 114), (59, true, 3), (60, true, 114), (62, true, 114), (63, true, 3), (64, true, 3), (66, true, 117), (67, true, 3), (68, true, 3), (70, true, 117), (72, true, 3), (73, true, 117), (75, true, 54), (76, true, 12), (77, true, 51), (78, true, 114), (80, true, 3), (81, true, 114), (83, true, 114), (84, true, 3), (85, true, 3), (87, true, 117), (88, true, 3), (89, true, 3), (90, true, 117), (91, true, 3), (92, true, 117), (93, true, 117), (94, true, 3), (95, true, 19), (96, true, 19), (97, true, 133), (98, true, 19), (99, true, 19), (100, true, 19), (101, true, 3), (103, true, 117), (104, true, 133), (105, true, 76), (106, true, 19), (108, true, 76), (109, true, 133), (110, true, 57), (113, true, 228), (115, true, 114), (117, true, 3), (118, true, 117), (119, true, 6), (121, true, 54), (122, true, 57), (123, true, 3), (124, true, 117), (125, true, 117), (126, true, 117), (127, true, 3), (128, true, 54), (129, true, 57), (130, true, 57), (132, true, 57), (133, true, 57), (134, false, 1143), (135, true, 57), (136, true, 57), (137, true, 57), (138, false, 789), (139, false, 513)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse119_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf239 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse119)
    (cert := [(0, true, 38), (1, true, 10), (2, true, 38), (3, true, 28), (5, true, 38), (6, true, 38), (7, true, 38), (8, true, 38), (11, true, 10), (13, true, 10), (14, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (20, true, 38), (21, true, 8), (22, true, 2), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 48), (27, true, 38), (29, true, 10), (30, true, 38), (32, true, 38), (34, true, 8), (36, true, 2), (38, true, 10), (40, true, 30), (41, true, 18), (43, true, 10), (44, true, 10), (45, true, 48), (46, true, 10), (47, true, 48), (48, true, 48), (49, true, 388), (51, true, 152), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 10), (57, true, 48), (58, true, 38), (59, true, 10), (60, true, 38), (61, true, 114), (63, true, 10), (65, true, 10), (66, true, 48), (67, true, 10), (69, true, 10), (70, true, 48), (71, true, 8), (72, true, 2), (73, true, 48), (74, true, 22), (77, true, 26), (79, true, 38), (80, true, 10), (81, true, 38), (82, true, 38), (84, true, 10), (86, true, 10), (87, true, 48), (88, true, 10), (89, true, 10), (90, true, 48), (91, true, 10), (92, true, 48), (93, true, 48), (94, true, 10), (98, true, 38), (99, true, 38), (102, true, 10), (103, true, 48), (104, true, 38), (107, true, 38), (111, true, 38), (112, true, 76), (114, true, 38), (116, true, 10), (118, true, 48), (120, true, 28), (121, true, 6), (122, true, 14), (123, true, 10), (124, true, 48), (125, true, 48), (126, true, 48), (127, true, 10), (128, true, 9), (129, true, 28), (130, true, 38), (131, true, 38), (132, true, 38), (133, true, 38), (134, false, 580), (135, true, 38), (136, true, 38), (137, true, 38), (138, false, 388), (139, true, 152), (140, false, 152)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse119_subset r hr


end ProofLab.Erdos1011N41
