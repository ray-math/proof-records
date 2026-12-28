import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse81

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf162 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse81)
    (cert := [(0, true, 8), (1, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (11, true, 10), (12, true, 8), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 8), (19, true, 4), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 12), (27, true, 5), (28, true, 2), (30, true, 5), (31, true, 5), (32, true, 2), (33, true, 2), (34, true, 12), (36, true, 2), (37, true, 2), (38, true, 12), (40, true, 2), (41, true, 12), (44, true, 6), (45, true, 6), (46, true, 22), (48, true, 178), (49, true, 58), (50, true, 36), (51, true, 2), (52, true, 10), (53, true, 10), (55, true, 74), (56, true, 2), (57, true, 2), (58, true, 12), (59, true, 5), (60, true, 2), (61, true, 5), (62, true, 5), (64, true, 2), (65, true, 2), (66, true, 12), (68, true, 2), (69, true, 2), (70, true, 12), (72, true, 2), (73, true, 12), (76, true, 12), (77, true, 22), (79, true, 5), (80, true, 2), (82, true, 5), (83, true, 5), (84, true, 2), (85, true, 2), (86, true, 12), (88, true, 2), (89, true, 2), (90, true, 12), (92, true, 2), (93, true, 12), (95, true, 12), (97, true, 22), (100, true, 2), (101, true, 10), (104, true, 5), (105, true, 2), (106, true, 12), (108, true, 10), (109, true, 5), (111, true, 5), (112, true, 10), (113, true, 2), (114, true, 12), (117, true, 12), (118, true, 22), (120, true, 2), (121, true, 12), (124, true, 12), (125, true, 22), (127, true, 12), (128, true, 22), (131, true, 22), (132, true, 2), (133, true, 3), (134, true, 68), (135, true, 10), (136, true, 46), (137, true, 84), (138, true, 10), (140, false, 2), (144, false, 58), (145, true, 178), (146, false, 36), (147, true, 20), (148, false, 74), (150, true, 10), (151, false, 260)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse81_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf163 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse81)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (18, true, 2), (25, true, 2), (26, true, 1), (29, true, 1), (31, true, 1), (35, true, 2), (39, true, 2), (42, true, 2), (43, true, 2), (47, true, 4), (52, true, 2), (53, true, 2), (54, true, 24), (55, true, 22), (58, true, 2), (59, true, 1), (61, true, 1), (63, true, 1), (67, true, 2), (71, true, 2), (74, true, 2), (75, true, 2), (78, true, 4), (79, true, 1), (81, true, 1), (83, true, 1), (87, true, 2), (91, true, 2), (94, true, 2), (96, true, 2), (98, true, 2), (99, true, 2), (102, true, 1), (103, true, 2), (107, true, 2), (109, true, 1), (110, true, 2), (111, true, 2), (112, true, 1), (115, true, 2), (116, true, 2), (119, true, 4), (122, true, 2), (123, true, 2), (126, true, 4), (127, true, 2), (129, true, 4), (130, true, 4), (133, true, 1), (134, true, 2), (135, true, 2), (136, true, 2), (137, true, 24), (147, true, 28), (148, false, 22), (150, true, 2), (151, true, 2), (152, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse81_subset r hr


end ProofLab.Erdos1011N41
