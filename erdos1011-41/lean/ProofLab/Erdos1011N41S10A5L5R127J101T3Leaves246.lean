import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse246

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf492 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse246)
    (cert := [(0, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (8, true, 4), (9, true, 4), (16, true, 1), (23, true, 1), (25, true, 2), (27, true, 2), (29, true, 2), (32, true, 1), (38, true, 1), (41, true, 1), (42, true, 1), (44, true, 4), (45, true, 3), (46, true, 4), (53, true, 1), (54, true, 2), (57, true, 2), (60, true, 2), (63, true, 1), (68, true, 1), (71, true, 1), (73, true, 1), (74, true, 2), (78, true, 2), (82, true, 2), (86, true, 1), (90, true, 1), (93, true, 1), (97, true, 1), (100, true, 2), (101, true, 4), (105, true, 1), (107, true, 4), (108, true, 2), (117, true, 4), (118, true, 2), (122, true, 1), (124, true, 1), (127, true, 1), (128, true, 1), (132, true, 1), (135, true, 1), (136, true, 1), (137, true, 4), (138, true, 4), (139, true, 4), (140, true, 4), (141, true, 4), (143, true, 4), (144, true, 2), (145, true, 4), (146, true, 2), (147, true, 4), (150, true, 4), (151, true, 4), (152, true, 4), (157, true, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse246_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf493 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse246)
    (cert := [(0, true, 57), (1, true, 3), (2, true, 57), (5, true, 54), (6, true, 57), (7, true, 57), (8, true, 57), (9, true, 57), (10, true, 57), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (17, true, 117), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 48), (23, true, 51), (24, true, 18), (25, true, 114), (26, true, 3), (28, true, 114), (29, true, 114), (30, true, 3), (31, true, 3), (33, true, 117), (34, true, 3), (35, true, 3), (36, true, 57), (37, true, 6), (38, true, 54), (39, true, 3), (40, true, 117), (43, true, 117), (47, true, 789), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 3), (52, true, 117), (55, true, 114), (56, true, 3), (58, true, 114), (59, true, 114), (61, true, 3), (62, true, 3), (64, true, 117), (65, true, 3), (66, true, 3), (67, true, 117), (69, true, 3), (70, true, 117), (72, true, 117), (75, true, 114), (76, true, 3), (77, true, 19), (78, true, 19), (79, true, 76), (80, true, 57), (81, true, 57), (83, true, 3), (84, true, 3), (85, true, 117), (87, true, 3), (88, true, 3), (89, true, 117), (91, true, 3), (92, true, 117), (94, true, 39), (95, true, 30), (96, true, 48), (98, true, 3), (99, true, 19), (100, true, 133), (102, true, 76), (103, true, 3), (104, true, 117), (106, true, 133), (109, true, 38), (110, true, 57), (111, true, 76), (112, true, 133), (113, true, 19), (114, true, 19), (115, true, 19), (116, true, 228), (119, true, 114), (120, true, 3), (121, true, 117), (123, true, 117), (125, true, 3), (126, true, 117), (128, true, 15), (129, true, 51), (130, true, 51), (131, true, 117), (133, true, 3), (134, true, 54), (137, true, 54), (138, true, 57), (139, true, 57), (141, true, 57), (142, true, 57), (144, false, 513), (146, false, 1143), (147, false, 789)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse246_subset r hr


end ProofLab.Erdos1011N41
