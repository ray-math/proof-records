import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse307

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf614 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse307)
    (cert := [(0, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (17, true, 4), (24, true, 4), (26, true, 7), (28, true, 7), (30, true, 7), (33, true, 4), (38, true, 4), (41, true, 4), (44, true, 4), (46, true, 14), (47, true, 14), (53, true, 4), (54, true, 7), (57, true, 7), (58, true, 7), (61, true, 4), (66, true, 4), (68, true, 2), (70, true, 2), (72, true, 4), (73, true, 7), (75, true, 7), (78, true, 7), (82, true, 4), (86, true, 4), (88, true, 4), (93, true, 4), (96, true, 7), (97, true, 14), (102, true, 2), (104, true, 2), (106, true, 7), (108, true, 14), (113, true, 7), (114, true, 14), (117, true, 4), (119, true, 4), (123, true, 4), (124, true, 2), (126, true, 2), (129, true, 2), (130, true, 2), (133, true, 4), (134, true, 3), (135, true, 14), (136, true, 14), (137, true, 14), (139, true, 14), (140, true, 14), (143, true, 14), (145, true, 14), (147, true, 14), (150, true, 14), (151, true, 14), (152, true, 14), (153, true, 14), (155, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse307_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf615 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse307)
    (cert := [(1, true, 3), (2, true, 57), (5, true, 57), (6, true, 54), (7, true, 57), (9, true, 57), (10, true, 57), (11, true, 57), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (18, true, 117), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 48), (24, true, 57), (25, true, 12), (26, true, 114), (27, true, 3), (29, true, 114), (30, true, 114), (31, true, 3), (32, true, 3), (34, true, 117), (35, true, 3), (36, true, 3), (37, true, 54), (38, true, 12), (39, true, 51), (40, true, 3), (42, true, 117), (43, true, 117), (45, true, 789), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 3), (52, true, 117), (55, true, 114), (56, true, 3), (57, true, 114), (58, true, 114), (59, true, 3), (60, true, 3), (62, true, 117), (63, true, 3), (64, true, 3), (65, true, 117), (67, true, 3), (69, true, 117), (71, true, 117), (73, true, 114), (74, true, 3), (76, true, 114), (77, true, 57), (78, true, 57), (79, true, 3), (80, true, 3), (81, true, 117), (83, true, 3), (84, true, 3), (85, true, 117), (87, true, 3), (89, true, 117), (90, true, 24), (91, true, 36), (92, true, 57), (94, true, 3), (95, true, 19), (96, true, 19), (97, true, 133), (98, true, 19), (99, true, 19), (100, true, 19), (101, true, 3), (103, true, 117), (105, true, 133), (106, true, 76), (107, true, 19), (109, true, 76), (110, true, 133), (111, true, 57), (112, true, 228), (115, true, 114), (116, true, 3), (118, true, 117), (120, true, 117), (121, true, 3), (122, true, 117), (124, true, 42), (125, true, 18), (127, true, 57), (128, true, 117), (131, true, 3), (132, true, 54), (135, true, 57), (136, true, 54), (137, true, 57), (138, true, 57), (139, true, 57), (140, true, 57), (141, true, 57), (142, false, 570), (143, false, 1200), (144, false, 789)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse307_subset r hr


end ProofLab.Erdos1011N41
