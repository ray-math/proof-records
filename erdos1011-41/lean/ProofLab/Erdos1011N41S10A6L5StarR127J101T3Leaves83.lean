import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse83

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf166 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse83)
    (cert := [(0, true, 8), (2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (8, true, 10), (9, true, 10), (11, true, 10), (12, true, 10), (13, true, 8), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 8), (20, true, 4), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 12), (28, true, 5), (29, true, 2), (31, true, 5), (32, true, 5), (33, true, 2), (34, true, 2), (35, true, 12), (37, true, 2), (38, true, 2), (39, true, 12), (41, true, 2), (42, true, 12), (45, true, 6), (46, true, 6), (47, true, 22), (49, true, 178), (50, true, 58), (51, true, 36), (52, true, 2), (53, true, 10), (55, true, 74), (56, true, 2), (57, true, 2), (59, true, 12), (60, true, 5), (61, true, 2), (62, true, 5), (63, true, 5), (65, true, 2), (66, true, 2), (67, true, 12), (69, true, 2), (70, true, 2), (71, true, 12), (73, true, 2), (74, true, 12), (77, true, 12), (78, true, 22), (80, true, 5), (81, true, 2), (83, true, 5), (84, true, 5), (85, true, 2), (86, true, 2), (87, true, 12), (89, true, 2), (90, true, 2), (91, true, 12), (93, true, 2), (94, true, 12), (96, true, 12), (98, true, 22), (101, true, 2), (102, true, 10), (105, true, 5), (106, true, 2), (107, true, 12), (109, true, 10), (110, true, 5), (112, true, 5), (113, true, 10), (114, true, 2), (115, true, 12), (118, true, 12), (119, true, 22), (121, true, 2), (122, true, 12), (125, true, 12), (126, true, 22), (128, true, 12), (129, true, 22), (132, true, 22), (133, true, 2), (134, true, 3), (135, true, 10), (136, true, 68), (137, true, 10), (138, true, 36), (139, true, 84), (140, true, 10), (142, false, 2), (146, false, 58), (147, true, 178), (148, false, 36), (149, true, 10), (150, false, 74), (151, true, 10), (152, true, 10), (153, false, 260)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse83_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf167 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse83)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (19, true, 2), (26, true, 2), (27, true, 1), (30, true, 1), (32, true, 1), (36, true, 2), (40, true, 2), (43, true, 2), (44, true, 2), (48, true, 4), (50, true, 2), (53, true, 2), (54, true, 24), (55, true, 20), (58, true, 2), (60, true, 1), (62, true, 1), (64, true, 1), (68, true, 2), (72, true, 2), (75, true, 2), (76, true, 2), (79, true, 4), (80, true, 1), (82, true, 1), (84, true, 1), (88, true, 2), (92, true, 2), (95, true, 2), (97, true, 2), (99, true, 2), (100, true, 2), (103, true, 1), (104, true, 2), (108, true, 2), (110, true, 1), (111, true, 2), (112, true, 2), (113, true, 1), (116, true, 2), (117, true, 2), (120, true, 4), (123, true, 2), (124, true, 2), (127, true, 4), (128, true, 2), (130, true, 4), (131, true, 4), (134, true, 1), (135, true, 2), (136, true, 2), (137, true, 2), (138, true, 2), (139, true, 22), (146, false, 2), (149, true, 26), (150, false, 20), (151, true, 2), (152, true, 2), (153, true, 2), (154, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse83_subset r hr


end ProofLab.Erdos1011N41
