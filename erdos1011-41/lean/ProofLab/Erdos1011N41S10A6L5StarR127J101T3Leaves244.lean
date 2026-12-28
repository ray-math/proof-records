import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse244

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf488 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse244)
    (cert := [(0, true, 44), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (11, true, 8), (13, true, 14), (14, true, 6), (16, true, 4), (17, true, 2), (19, true, 7), (22, true, 7), (24, true, 7), (26, true, 2), (27, true, 4), (29, true, 6), (31, true, 6), (33, true, 6), (35, true, 14), (36, true, 6), (37, true, 44), (38, true, 44), (39, true, 30), (40, true, 14), (41, true, 14), (42, true, 168), (47, true, 6), (48, true, 7), (51, true, 14), (52, true, 14), (53, true, 7), (55, true, 7), (57, true, 6), (59, true, 6), (61, true, 6), (63, true, 6), (65, true, 20), (66, true, 7), (69, true, 14), (70, true, 14), (71, true, 7), (73, true, 7), (75, true, 6), (77, true, 6), (79, true, 6), (81, true, 6), (83, true, 20), (84, true, 7), (85, true, 14), (87, true, 6), (88, true, 7), (89, true, 14), (92, true, 7), (93, true, 14), (95, true, 6), (97, true, 6), (98, true, 20), (100, true, 6), (102, true, 6), (104, true, 20), (107, true, 6), (109, true, 20), (111, true, 20), (114, true, 3), (115, true, 4), (116, true, 44), (117, true, 44), (118, true, 14), (119, true, 14), (121, true, 88), (122, true, 28), (123, false, 30), (124, false, 168), (125, true, 28), (126, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse244_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf489 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse244)
    (cert := [(0, true, 190), (1, true, 8), (2, true, 8), (5, true, 8), (6, true, 8), (7, true, 72), (8, true, 2), (9, true, 6), (10, true, 4), (12, true, 8), (15, true, 8), (16, true, 8), (18, true, 8), (19, true, 4), (20, true, 2), (21, true, 8), (23, true, 6), (24, true, 6), (25, true, 8), (28, true, 8), (30, true, 8), (31, true, 8), (32, true, 8), (34, true, 22), (37, true, 282), (38, true, 190), (39, true, 182), (40, true, 8), (41, true, 72), (43, true, 136), (44, true, 64), (45, true, 64), (46, true, 8), (49, true, 14), (50, true, 92), (54, true, 14), (56, true, 14), (57, true, 8), (58, true, 8), (60, true, 8), (62, true, 8), (64, true, 22), (66, true, 4), (67, true, 8), (68, true, 2), (71, true, 8), (72, true, 6), (74, true, 14), (75, true, 8), (76, true, 8), (78, true, 8), (80, true, 8), (82, true, 22), (86, true, 28), (87, true, 8), (90, true, 28), (91, true, 14), (93, true, 28), (94, true, 14), (95, true, 8), (96, true, 8), (98, true, 22), (99, true, 8), (101, true, 8), (103, true, 22), (105, true, 4), (106, true, 4), (108, true, 22), (110, true, 22), (112, true, 4), (113, true, 3), (116, true, 190), (117, true, 190), (118, true, 8), (119, true, 8), (120, true, 8), (121, true, 472), (122, true, 80), (123, false, 182), (124, true, 136), (127, false, 64), (128, false, 64), (129, false, 92)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse244_subset r hr


end ProofLab.Erdos1011N41
