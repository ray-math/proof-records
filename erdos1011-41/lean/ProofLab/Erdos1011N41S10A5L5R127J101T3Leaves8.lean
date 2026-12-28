import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse8)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (6, true, 12), (8, true, 12), (11, true, 12), (12, true, 8), (13, true, 8), (14, true, 12), (15, true, 20), (17, true, 20), (18, true, 20), (20, true, 20), (21, true, 40), (23, true, 20), (24, true, 20), (25, true, 20), (28, true, 20), (30, true, 40), (31, true, 7), (33, true, 20), (35, true, 7), (36, true, 7), (37, true, 20), (38, true, 20), (39, true, 40), (41, true, 20), (42, true, 20), (43, true, 40), (45, true, 20), (47, true, 40), (48, true, 40), (50, true, 96), (53, true, 20), (55, true, 20), (57, true, 12), (58, true, 12), (59, true, 20), (61, true, 8), (62, true, 12), (63, true, 40), (66, true, 7), (67, true, 20), (68, true, 7), (70, true, 7), (72, true, 20), (73, true, 20), (74, true, 40), (75, true, 20), (76, true, 8), (77, true, 12), (78, true, 40), (79, true, 20), (81, true, 40), (82, true, 40), (83, true, 2), (84, true, 5), (85, true, 12), (86, true, 8), (87, true, 7), (88, true, 7), (89, true, 20), (90, true, 20), (91, true, 40), (92, true, 20), (93, true, 20), (94, true, 40), (96, true, 20), (98, true, 40), (100, true, 40), (101, true, 20), (102, true, 5), (103, true, 10), (104, true, 12), (107, true, 4), (108, true, 12), (109, true, 4), (110, true, 40), (111, true, 12), (112, true, 5), (113, true, 5), (114, true, 5), (116, true, 5), (117, true, 5), (118, true, 5), (119, true, 7), (120, true, 5), (121, true, 20), (123, true, 40), (126, true, 40), (127, true, 20), (128, true, 40), (129, true, 40), (130, true, 40), (132, true, 7), (133, true, 3), (135, true, 4), (136, true, 12), (137, true, 12), (138, true, 12), (139, false, 348), (141, false, 328), (143, false, 428), (144, false, 188), (145, true, 24), (146, false, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse8_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse8)
    (cert := [(3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (22, true, 4), (23, true, 2), (24, true, 2), (26, true, 2), (27, true, 2), (29, true, 4), (32, true, 1), (33, true, 2), (34, true, 1), (36, true, 1), (37, true, 2), (38, true, 2), (40, true, 4), (41, true, 2), (42, true, 2), (44, true, 4), (45, true, 2), (46, true, 4), (49, true, 4), (51, true, 2), (52, true, 8), (54, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (60, true, 2), (61, true, 2), (64, true, 4), (65, true, 1), (67, true, 2), (68, true, 1), (69, true, 1), (71, true, 2), (73, true, 2), (74, true, 4), (75, true, 2), (77, true, 2), (78, true, 4), (79, true, 2), (80, true, 4), (82, true, 4), (84, true, 1), (85, true, 2), (87, true, 1), (88, true, 1), (89, true, 2), (90, true, 2), (91, true, 4), (92, true, 2), (93, true, 2), (94, true, 4), (95, true, 2), (97, true, 4), (99, true, 4), (101, true, 2), (104, true, 1), (105, true, 1), (106, true, 1), (107, true, 1), (108, true, 1), (110, true, 4), (112, true, 1), (113, true, 1), (115, true, 1), (117, true, 1), (118, true, 2), (122, true, 2), (124, true, 4), (125, true, 4), (127, true, 2), (128, true, 4), (129, true, 4), (131, true, 4), (132, true, 1), (134, true, 2), (135, true, 2), (136, true, 2), (137, true, 2), (138, true, 2), (139, false, 24), (141, false, 36), (143, false, 30), (144, false, 40), (145, true, 4), (146, true, 2), (147, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse8_subset r hr


end ProofLab.Erdos1011N41
