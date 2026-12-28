import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (28, true, 10), (39, true, 10), (41, true, 10), (44, true, 10), (45, true, 10), (49, true, 10), (55, true, 10), (58, true, 10), (59, true, 10), (62, true, 70), (75, true, 10), (77, true, 10), (80, true, 10), (82, true, 10), (86, true, 10), (91, true, 10), (94, true, 10), (96, true, 10), (97, true, 10), (101, true, 10), (102, true, 10), (105, true, 10), (109, true, 10), (113, true, 10), (114, true, 10), (117, true, 20), (122, true, 10), (123, true, 10), (126, true, 10), (127, true, 10), (128, true, 2), (129, true, 2), (130, true, 2), (131, true, 2), (132, true, 2), (133, true, 12), (134, true, 2), (135, true, 10), (137, true, 10), (140, true, 10), (142, true, 10), (144, true, 10), (146, true, 10), (147, true, 5), (149, true, 10), (151, true, 10), (152, true, 10), (153, true, 10), (154, true, 10), (156, false, 20), (158, false, 30), (160, false, 60), (161, false, 20), (163, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse0)
    (cert := [(3, true, 2), (5, true, 2), (7, true, 1), (8, true, 1), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 3), (22, true, 1), (23, true, 1), (24, true, 3), (25, true, 1), (26, true, 3), (27, true, 2), (28, true, 5), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 3), (33, true, 1), (34, true, 1), (35, true, 3), (36, true, 1), (37, true, 3), (38, true, 2), (39, true, 5), (40, true, 1), (41, true, 1), (42, true, 3), (43, true, 1), (46, true, 1), (47, true, 3), (48, true, 2), (50, true, 5), (51, true, 1), (52, true, 3), (53, true, 2), (54, true, 5), (56, true, 1), (57, true, 2), (58, true, 5), (60, true, 4), (61, true, 19), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 3), (67, true, 1), (68, true, 1), (69, true, 3), (70, true, 1), (71, true, 3), (72, true, 1), (73, true, 1), (74, true, 5), (76, true, 1), (77, true, 1), (78, true, 3), (79, true, 1), (81, true, 1), (83, true, 3), (84, true, 2), (85, true, 5), (87, true, 1), (88, true, 3), (89, true, 1), (90, true, 1), (91, true, 5), (92, true, 1), (93, true, 2), (94, true, 5), (95, true, 4), (98, true, 1), (99, true, 3), (100, true, 1), (102, true, 1), (103, true, 3), (104, true, 2), (105, true, 5), (106, true, 1), (107, true, 3), (108, true, 2), (110, true, 5), (111, true, 1), (112, true, 2), (113, true, 5), (114, true, 4), (115, true, 2), (116, true, 1), (118, true, 1), (119, true, 1), (120, true, 1), (121, true, 1), (122, true, 5), (124, true, 2), (125, true, 1), (131, true, 1), (133, true, 2), (136, true, 2), (138, true, 5), (139, true, 4), (141, true, 2), (143, true, 5), (145, true, 4), (146, true, 4), (148, true, 1), (149, true, 1), (150, true, 1), (151, true, 2), (152, true, 2), (153, true, 1), (154, true, 1), (155, true, 1), (156, false, 48), (157, false, 12), (158, false, 43), (159, false, 1), (160, false, 48), (161, false, 31), (163, true, 1), (166, false, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse0_subset r hr


end ProofLab.Erdos1011N41
