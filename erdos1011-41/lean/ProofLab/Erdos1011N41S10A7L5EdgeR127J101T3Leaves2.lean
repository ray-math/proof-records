import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse2)
    (cert := [(0, true, 42), (1, true, 14), (2, true, 42), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 28), (7, true, 28), (8, true, 28), (9, true, 14), (10, true, 42), (11, true, 42), (12, true, 42), (13, true, 42), (14, true, 36), (15, true, 42), (16, true, 42), (17, true, 42), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 14), (22, true, 14), (23, true, 14), (24, true, 6), (25, true, 14), (26, true, 14), (27, true, 14), (28, true, 14), (29, true, 6), (30, true, 14), (31, true, 21), (32, true, 7), (33, true, 14), (34, true, 14), (35, true, 21), (36, true, 6), (37, true, 14), (38, true, 6), (39, true, 14), (40, true, 6), (41, true, 6), (42, true, 48), (43, true, 14), (44, true, 14), (46, true, 14), (48, true, 14), (49, true, 6), (50, true, 14), (51, true, 21), (52, true, 21), (53, true, 14), (54, true, 21), (55, true, 6), (56, true, 14), (57, true, 6), (59, true, 14), (60, true, 6), (61, true, 6), (62, true, 48), (66, true, 14), (67, true, 21), (68, true, 21), (69, true, 14), (70, true, 21), (71, true, 6), (73, true, 14), (74, true, 6), (75, true, 14), (76, true, 6), (77, true, 6), (79, true, 48), (80, true, 14), (81, true, 28), (82, true, 7), (83, true, 7), (84, true, 21), (85, true, 6), (86, true, 14), (87, true, 7), (88, true, 21), (89, true, 21), (91, true, 14), (92, true, 42), (93, true, 21), (94, true, 6), (95, true, 6), (97, true, 48), (99, true, 14), (100, true, 6), (101, true, 6), (103, true, 48), (105, true, 14), (106, true, 6), (108, true, 48), (109, true, 10), (110, true, 10), (111, true, 28), (113, true, 90), (114, true, 14), (115, true, 6), (116, true, 15), (117, true, 28), (118, true, 14), (119, true, 14), (120, true, 28), (121, true, 28), (122, true, 14), (123, false, 294), (124, true, 28), (125, false, 56), (126, false, 462)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse2)
    (cert := [(0, true, 6), (1, true, 2), (2, true, 6), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 2), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (30, true, 2), (31, true, 3), (32, true, 1), (33, true, 2), (34, true, 2), (35, true, 3), (37, true, 2), (39, true, 2), (42, true, 6), (43, true, 2), (44, true, 2), (45, true, 2), (47, true, 2), (50, true, 2), (51, true, 3), (52, true, 3), (53, true, 2), (54, true, 3), (56, true, 2), (58, true, 2), (63, true, 4), (64, true, 2), (65, true, 2), (67, true, 3), (68, true, 3), (69, true, 2), (70, true, 3), (72, true, 2), (75, true, 2), (78, true, 6), (80, true, 2), (81, true, 4), (82, true, 1), (83, true, 1), (84, true, 3), (86, true, 2), (87, true, 1), (88, true, 3), (89, true, 3), (90, true, 2), (92, true, 6), (93, true, 3), (96, true, 6), (98, true, 2), (102, true, 6), (104, true, 2), (107, true, 6), (110, true, 4), (111, true, 2), (112, true, 12), (114, true, 2), (116, true, 3), (117, true, 4), (118, true, 2), (119, true, 2), (120, true, 4), (121, true, 4), (122, true, 2), (123, false, 56), (124, true, 4), (125, false, 40), (126, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse2_subset r hr


end ProofLab.Erdos1011N41
