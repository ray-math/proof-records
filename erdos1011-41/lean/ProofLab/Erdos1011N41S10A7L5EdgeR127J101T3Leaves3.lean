import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse3)
    (cert := [(0, true, 6), (1, true, 2), (3, true, 6), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 2), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (20, true, 6), (21, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (29, true, 2), (31, true, 2), (33, true, 2), (36, true, 2), (38, true, 2), (40, true, 2), (42, true, 2), (45, true, 3), (46, true, 1), (47, true, 2), (48, true, 2), (50, true, 3), (52, true, 2), (54, true, 2), (56, true, 4), (57, true, 2), (58, true, 2), (60, true, 2), (62, true, 2), (65, true, 2), (67, true, 2), (70, true, 3), (71, true, 3), (72, true, 2), (73, true, 3), (75, true, 2), (77, true, 2), (79, true, 6), (81, true, 2), (83, true, 3), (85, true, 3), (86, true, 2), (87, true, 3), (90, true, 2), (92, true, 2), (94, true, 6), (96, true, 2), (98, true, 4), (99, true, 1), (100, true, 1), (101, true, 3), (102, true, 2), (103, true, 1), (104, true, 3), (105, true, 3), (106, true, 2), (107, true, 6), (109, true, 3), (111, true, 6), (113, true, 2), (115, true, 6), (117, true, 2), (119, true, 6), (122, true, 2), (123, true, 4), (124, true, 12), (127, true, 2), (129, true, 3), (130, true, 4), (131, true, 2), (132, true, 2), (133, true, 4), (134, true, 4), (135, true, 2), (137, false, 42), (138, true, 4), (139, true, 4), (140, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse3)
    (cert := [(2, true, 62), (3, true, 68), (7, true, 68), (8, true, 62), (9, true, 62), (11, true, 68), (12, true, 68), (13, true, 68), (14, true, 68), (15, true, 68), (16, true, 68), (17, true, 68), (18, true, 68), (19, true, 68), (20, true, 6), (22, true, 6), (24, true, 6), (26, true, 6), (28, true, 6), (30, true, 6), (32, true, 6), (34, true, 4), (35, true, 2), (37, true, 6), (39, true, 6), (41, true, 6), (43, true, 6), (44, true, 31), (46, true, 31), (49, true, 31), (51, true, 6), (53, true, 6), (55, true, 6), (56, true, 62), (59, true, 6), (61, true, 6), (63, true, 2), (64, true, 4), (66, true, 6), (68, true, 6), (69, true, 31), (71, true, 31), (73, true, 31), (74, true, 6), (76, true, 6), (78, true, 6), (80, true, 62), (82, true, 6), (83, true, 31), (84, true, 31), (88, true, 31), (89, true, 6), (91, true, 6), (93, true, 6), (95, true, 62), (97, true, 6), (98, true, 31), (99, true, 62), (102, true, 31), (103, true, 62), (107, true, 31), (108, true, 62), (110, true, 6), (112, true, 62), (114, true, 6), (116, true, 62), (118, true, 6), (120, true, 62), (121, true, 62), (125, true, 62), (126, true, 62), (128, true, 6), (129, true, 31), (130, true, 68), (131, true, 68), (132, true, 62), (133, true, 62), (134, true, 62), (136, true, 6), (138, true, 68), (139, true, 68), (140, true, 68), (141, false, 310)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse3_subset r hr


end ProofLab.Erdos1011N41
