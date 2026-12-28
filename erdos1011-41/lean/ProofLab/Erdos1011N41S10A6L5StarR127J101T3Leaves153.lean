import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse153

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf306 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse153)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 8), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 12), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 6), (22, true, 6), (24, true, 5), (25, true, 2), (26, true, 5), (29, true, 5), (30, true, 2), (31, true, 2), (32, true, 12), (33, true, 2), (34, true, 2), (35, true, 4), (37, true, 8), (38, true, 2), (39, true, 12), (40, true, 12), (42, true, 22), (43, true, 84), (44, true, 10), (45, true, 10), (46, true, 192), (47, true, 236), (51, true, 2), (52, true, 246), (53, true, 2), (54, true, 2), (55, true, 12), (56, true, 108), (57, true, 5), (59, true, 2), (60, true, 5), (62, true, 5), (64, true, 98), (65, true, 2), (66, true, 2), (67, true, 12), (68, true, 2), (69, true, 2), (70, true, 12), (71, true, 2), (72, true, 12), (73, true, 12), (74, true, 22), (75, true, 5), (77, true, 2), (78, true, 5), (81, true, 5), (82, true, 2), (83, true, 2), (85, true, 12), (86, true, 2), (87, true, 2), (88, true, 12), (89, true, 2), (90, true, 12), (91, true, 12), (92, true, 22), (93, true, 2), (94, true, 5), (96, true, 10), (97, true, 2), (98, true, 12), (100, true, 5), (101, true, 10), (104, true, 10), (105, true, 5), (111, true, 2), (112, true, 12), (113, true, 12), (114, true, 22), (115, true, 2), (116, true, 12), (117, true, 12), (118, true, 22), (119, true, 12), (120, true, 22), (121, true, 22), (123, true, 2), (124, true, 3), (125, true, 10), (126, true, 234), (127, true, 94), (128, true, 10), (129, true, 10), (130, false, 84), (131, false, 2), (132, true, 212), (133, false, 236), (135, false, 98), (138, true, 246), (139, true, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse153_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf307 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse153)
    (cert := [(0, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (15, true, 8), (22, true, 8), (23, true, 5), (24, true, 2), (27, true, 7), (28, true, 7), (32, true, 8), (36, true, 8), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 40), (44, true, 8), (45, true, 8), (46, true, 88), (47, true, 152), (48, true, 8), (49, true, 8), (50, true, 160), (55, true, 8), (57, true, 3), (58, true, 4), (60, true, 7), (61, true, 1), (63, true, 6), (64, true, 40), (67, true, 8), (70, true, 8), (72, true, 8), (73, true, 8), (74, true, 16), (75, true, 6), (76, true, 1), (79, true, 7), (80, true, 7), (84, true, 8), (88, true, 8), (90, true, 8), (91, true, 8), (92, true, 16), (95, true, 15), (98, true, 8), (99, true, 1), (100, true, 2), (102, true, 12), (103, true, 6), (106, true, 4), (107, true, 11), (108, true, 1), (109, true, 4), (110, true, 1), (112, true, 8), (113, true, 8), (114, true, 16), (116, true, 8), (117, true, 8), (118, true, 16), (119, true, 8), (120, true, 16), (121, true, 16), (122, true, 3), (124, true, 1), (125, true, 8), (126, true, 160), (127, true, 48), (128, true, 8), (129, true, 8), (130, false, 40), (132, true, 104), (133, false, 152), (135, false, 40), (137, true, 176)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse153_subset r hr


end ProofLab.Erdos1011N41
