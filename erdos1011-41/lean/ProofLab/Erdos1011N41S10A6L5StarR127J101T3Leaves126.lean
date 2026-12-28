import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse126

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf252 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse126)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (18, true, 6), (24, true, 6), (25, true, 6), (28, true, 6), (30, true, 6), (33, true, 6), (38, true, 6), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 42), (46, true, 78), (47, true, 114), (48, true, 108), (52, true, 6), (53, true, 6), (57, true, 6), (58, true, 6), (59, true, 8), (64, true, 30), (67, true, 6), (70, true, 6), (72, true, 6), (73, true, 6), (74, true, 12), (77, true, 6), (79, true, 6), (82, true, 6), (83, true, 14), (84, true, 6), (85, true, 8), (86, true, 6), (87, true, 14), (91, true, 6), (94, true, 6), (96, true, 6), (97, true, 6), (98, true, 12), (102, true, 12), (105, true, 6), (108, true, 12), (109, true, 6), (110, true, 4), (113, true, 8), (114, true, 2), (115, true, 4), (117, true, 6), (118, true, 6), (119, true, 12), (122, true, 6), (123, true, 6), (124, true, 12), (126, true, 6), (127, true, 12), (128, true, 12), (129, true, 3), (132, true, 108), (133, true, 48), (134, true, 6), (135, true, 6), (136, true, 6), (137, false, 42), (140, true, 78), (141, false, 108), (142, true, 114), (143, false, 30), (144, false, 8), (145, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse126_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf253 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse126)
    (cert := [(0, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 8), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 12), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 4), (24, true, 8), (26, true, 5), (27, true, 2), (28, true, 5), (29, true, 5), (31, true, 2), (32, true, 2), (34, true, 12), (35, true, 2), (36, true, 2), (37, true, 4), (39, true, 8), (40, true, 2), (41, true, 12), (42, true, 12), (44, true, 22), (45, true, 160), (46, true, 268), (47, true, 160), (48, true, 150), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 12), (54, true, 5), (55, true, 2), (56, true, 5), (58, true, 5), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 108), (64, true, 98), (65, true, 2), (66, true, 2), (67, true, 12), (68, true, 2), (69, true, 2), (70, true, 12), (71, true, 2), (72, true, 12), (73, true, 12), (75, true, 22), (76, true, 5), (78, true, 2), (80, true, 5), (81, true, 5), (88, true, 2), (89, true, 2), (90, true, 12), (92, true, 2), (93, true, 2), (94, true, 12), (95, true, 2), (96, true, 12), (97, true, 12), (99, true, 22), (100, true, 2), (101, true, 5), (103, true, 10), (104, true, 2), (105, true, 12), (106, true, 10), (107, true, 5), (111, true, 5), (112, true, 10), (116, true, 2), (117, true, 12), (118, true, 12), (120, true, 22), (121, true, 2), (122, true, 12), (123, true, 12), (125, true, 22), (126, true, 12), (127, true, 22), (128, true, 22), (130, true, 2), (131, true, 3), (132, true, 160), (133, true, 168), (135, true, 10), (137, false, 160), (138, false, 2), (140, true, 268), (141, false, 150), (142, true, 160), (143, false, 98), (144, true, 138)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse126_subset r hr


end ProofLab.Erdos1011N41
