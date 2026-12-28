import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse34

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf68 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse34)
    (cert := [(0, true, 19), (3, true, 19), (4, true, 16), (6, true, 16), (7, true, 16), (9, true, 3), (11, true, 19), (12, true, 19), (13, true, 19), (14, true, 19), (15, true, 19), (16, true, 3), (17, true, 424), (18, true, 19), (19, true, 19), (20, true, 187), (21, true, 3), (22, true, 3), (23, true, 2), (24, true, 1), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 16), (29, true, 3), (30, true, 3), (31, true, 2), (32, true, 1), (33, true, 3), (34, true, 16), (35, true, 3), (36, true, 8), (40, true, 8), (41, true, 3), (43, true, 8), (44, true, 16), (45, true, 3), (46, true, 16), (47, true, 3), (48, true, 16), (49, true, 16), (52, true, 32), (53, true, 3), (54, true, 3), (55, true, 19), (56, true, 9), (57, true, 405), (58, true, 3), (59, true, 16), (60, true, 3), (61, true, 8), (63, true, 184), (64, true, 8), (67, true, 3), (69, true, 8), (70, true, 16), (71, true, 3), (72, true, 16), (73, true, 3), (74, true, 16), (75, true, 16), (76, true, 32), (77, true, 3), (78, true, 8), (80, true, 168), (81, true, 8), (83, true, 3), (84, true, 8), (86, true, 16), (87, true, 3), (88, true, 16), (89, true, 3), (90, true, 16), (91, true, 16), (92, true, 32), (93, true, 3), (95, true, 8), (96, true, 16), (100, true, 16), (101, true, 8), (102, true, 16), (104, true, 3), (108, true, 11), (109, true, 3), (110, true, 10), (113, true, 16), (114, true, 16), (115, true, 32), (116, true, 3), (117, true, 16), (118, true, 16), (119, true, 32), (120, true, 3), (121, true, 16), (122, true, 32), (124, true, 32), (125, true, 48), (126, true, 11), (127, true, 8), (129, true, 8), (130, true, 16), (131, true, 421), (133, true, 16), (134, true, 16), (135, true, 3), (136, false, 3), (137, true, 184), (138, false, 405), (139, true, 28), (141, false, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse34_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse34)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (5, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 42), (37, true, 4), (38, true, 2), (39, true, 5), (40, true, 1), (42, true, 6), (50, true, 3), (51, true, 3), (56, true, 18), (57, true, 39), (62, true, 6), (63, true, 3), (65, true, 5), (66, true, 1), (68, true, 18), (76, true, 6), (78, true, 1), (79, true, 5), (81, true, 4), (82, true, 2), (84, true, 3), (85, true, 3), (92, true, 6), (94, true, 5), (97, true, 3), (98, true, 1), (99, true, 3), (103, true, 12), (105, true, 2), (106, true, 5), (107, true, 3), (108, true, 12), (111, true, 3), (112, true, 3), (115, true, 6), (119, true, 6), (122, true, 6), (123, true, 3), (124, true, 3), (125, true, 12), (128, true, 3), (131, true, 42), (132, true, 3), (137, true, 3), (138, false, 39), (139, true, 18), (142, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse34_subset r hr


end ProofLab.Erdos1011N41
