import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (6, true, 44), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 44), (12, true, 14), (13, true, 14), (14, true, 194), (15, true, 14), (16, true, 14), (17, true, 8), (24, true, 6), (29, true, 6), (32, true, 7), (33, true, 7), (35, true, 7), (38, true, 6), (41, true, 6), (43, true, 6), (44, true, 4), (45, true, 2), (46, true, 2), (47, true, 14), (48, true, 4), (51, true, 14), (52, true, 14), (53, true, 44), (54, true, 30), (55, true, 30), (56, true, 180), (59, true, 6), (63, true, 7), (64, true, 7), (66, true, 7), (67, true, 14), (69, true, 6), (72, true, 6), (75, true, 6), (76, true, 6), (78, true, 20), (80, true, 7), (82, true, 7), (84, true, 7), (85, true, 6), (88, true, 6), (92, true, 6), (93, true, 6), (94, true, 20), (97, true, 7), (99, true, 14), (101, true, 6), (102, true, 7), (103, true, 7), (104, true, 7), (107, true, 7), (108, true, 14), (110, true, 6), (111, true, 6), (113, true, 20), (116, true, 6), (117, true, 6), (119, true, 20), (122, true, 6), (124, true, 20), (125, true, 20), (127, true, 34), (131, true, 6), (132, true, 1), (133, true, 14), (134, true, 180), (135, true, 44), (136, true, 14), (141, false, 30), (142, true, 74), (143, false, 180), (144, true, 14), (147, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22)
    (cert := [(0, true, 12), (3, true, 12), (4, true, 10), (5, true, 10), (6, true, 115), (7, true, 2), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 117), (12, true, 12), (13, true, 2), (14, true, 12), (15, true, 12), (16, true, 269), (17, true, 12), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 10), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 10), (30, true, 2), (31, true, 5), (33, true, 5), (34, true, 2), (36, true, 5), (37, true, 10), (39, true, 2), (40, true, 10), (42, true, 2), (43, true, 10), (44, true, 10), (46, true, 20), (49, true, 2), (50, true, 2), (53, true, 117), (54, true, 111), (55, true, 105), (57, true, 267), (58, true, 2), (60, true, 10), (61, true, 2), (62, true, 257), (63, true, 5), (64, true, 5), (65, true, 2), (66, true, 5), (68, true, 10), (70, true, 2), (71, true, 10), (73, true, 2), (74, true, 10), (76, true, 10), (77, true, 20), (79, true, 2), (80, true, 5), (81, true, 5), (83, true, 2), (84, true, 5), (86, true, 10), (87, true, 2), (89, true, 10), (90, true, 2), (91, true, 10), (93, true, 10), (95, true, 20), (96, true, 2), (98, true, 5), (99, true, 10), (100, true, 10), (102, true, 5), (104, true, 10), (105, true, 2), (106, true, 7), (107, true, 2), (108, true, 6), (109, true, 10), (111, true, 10), (112, true, 20), (114, true, 2), (115, true, 10), (117, true, 10), (118, true, 20), (120, true, 2), (121, true, 10), (123, true, 20), (125, true, 20), (126, true, 30), (128, true, 7), (129, true, 5), (130, true, 5), (133, true, 10), (134, true, 10), (135, true, 105), (136, true, 10), (137, true, 10), (138, true, 2), (139, false, 2), (141, false, 105), (142, true, 228), (143, true, 267), (144, false, 257)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse22_subset r hr


end ProofLab.Erdos1011N41
