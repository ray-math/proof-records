import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse68

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf136 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse68)
    (cert := [(0, true, 16), (2, true, 15), (3, true, 16), (6, true, 16), (8, true, 16), (9, true, 16), (10, true, 1), (11, true, 16), (12, true, 16), (13, true, 16), (14, true, 32), (15, true, 16), (16, true, 16), (17, true, 15), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 17), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 14), (30, true, 3), (31, true, 8), (33, true, 1), (35, true, 8), (36, true, 8), (38, true, 1), (39, true, 1), (40, true, 17), (42, true, 1), (43, true, 1), (44, true, 17), (46, true, 1), (47, true, 17), (49, true, 6), (50, true, 11), (51, true, 33), (53, true, 226), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 17), (59, true, 8), (60, true, 1), (62, true, 8), (63, true, 8), (64, true, 16), (65, true, 8), (66, true, 16), (67, true, 8), (68, true, 16), (69, true, 1), (70, true, 1), (71, true, 17), (73, true, 1), (74, true, 1), (75, true, 17), (77, true, 1), (78, true, 17), (80, true, 17), (81, true, 33), (83, true, 8), (85, true, 1), (86, true, 8), (88, true, 8), (89, true, 1), (90, true, 1), (92, true, 14), (93, true, 3), (94, true, 1), (95, true, 1), (97, true, 17), (98, true, 1), (100, true, 17), (101, true, 17), (103, true, 33), (104, true, 1), (107, true, 8), (108, true, 16), (109, true, 1), (110, true, 17), (113, true, 8), (114, true, 8), (115, true, 8), (116, true, 8), (117, true, 16), (118, true, 1), (119, true, 17), (121, true, 7), (122, true, 10), (123, true, 33), (125, true, 1), (126, true, 17), (128, true, 17), (129, true, 33), (131, true, 17), (132, true, 33), (134, true, 33), (135, true, 1), (136, true, 7), (137, true, 16), (139, true, 15), (140, true, 16), (141, true, 16), (143, false, 1), (148, false, 226), (149, true, 48), (150, false, 16), (151, false, 361)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse68_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf137 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse68)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 1), (7, true, 1), (8, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 4), (15, true, 2), (16, true, 2), (17, true, 2), (24, true, 2), (29, true, 2), (32, true, 1), (34, true, 1), (37, true, 1), (41, true, 2), (45, true, 2), (48, true, 2), (50, true, 2), (52, true, 4), (53, true, 26), (57, true, 2), (58, true, 1), (61, true, 1), (63, true, 1), (64, true, 2), (66, true, 2), (67, true, 3), (68, true, 2), (72, true, 2), (76, true, 2), (79, true, 2), (80, true, 2), (82, true, 4), (84, true, 1), (87, true, 1), (88, true, 1), (91, true, 2), (96, true, 2), (99, true, 2), (101, true, 2), (102, true, 4), (105, true, 1), (106, true, 2), (111, true, 2), (112, true, 1), (114, true, 2), (116, true, 2), (117, true, 1), (120, true, 2), (122, true, 2), (124, true, 4), (127, true, 2), (128, true, 2), (130, true, 4), (131, true, 2), (133, true, 4), (134, true, 4), (136, true, 1), (138, true, 2), (139, true, 2), (140, true, 2), (141, true, 1), (148, false, 26), (149, true, 7), (150, false, 2), (151, true, 2), (152, false, 41)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse68_subset r hr


end ProofLab.Erdos1011N41
