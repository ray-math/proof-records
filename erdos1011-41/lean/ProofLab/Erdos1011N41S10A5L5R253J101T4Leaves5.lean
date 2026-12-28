import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse5)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 5), (4, true, 5), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (13, true, 5), (17, true, 2), (30, true, 5), (33, true, 5), (36, true, 2), (40, true, 2), (43, true, 2), (45, true, 2), (46, true, 2), (49, true, 4), (50, true, 8), (52, true, 5), (62, true, 50), (64, true, 5), (66, true, 5), (68, true, 2), (71, true, 2), (73, true, 2), (75, true, 2), (77, true, 2), (78, true, 12), (81, true, 5), (92, true, 2), (93, true, 5), (94, true, 5), (95, true, 5), (96, true, 5), (98, true, 5), (100, true, 5), (102, true, 10), (104, true, 2), (106, true, 2), (108, true, 2), (112, true, 12), (115, true, 2), (117, true, 2), (119, true, 2), (121, true, 12), (123, true, 2), (126, true, 12), (129, true, 10), (130, true, 2), (131, true, 6), (133, true, 4), (134, true, 2), (135, true, 5), (137, true, 5), (138, true, 5), (140, true, 5), (146, true, 2), (147, true, 3), (148, true, 5), (149, true, 5), (150, true, 10), (151, true, 8), (152, true, 5), (153, true, 10), (155, false, 50), (158, true, 10), (161, true, 10), (162, true, 10), (163, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse5)
    (cert := [(0, true, 114), (2, true, 90), (5, true, 123), (6, true, 96), (7, true, 123), (8, true, 114), (9, true, 114), (10, true, 123), (11, true, 9), (12, true, 9), (14, true, 9), (15, true, 9), (16, true, 95), (18, true, 9), (19, true, 9), (20, true, 9), (21, true, 9), (22, true, 9), (23, true, 9), (24, true, 9), (25, true, 9), (26, true, 9), (27, true, 9), (28, true, 9), (29, true, 9), (31, true, 57), (32, true, 33), (33, true, 24), (34, true, 9), (35, true, 104), (37, true, 9), (38, true, 9), (39, true, 104), (41, true, 9), (42, true, 104), (44, true, 95), (47, true, 95), (48, true, 218), (51, true, 9), (52, true, 57), (53, true, 9), (54, true, 9), (55, true, 9), (56, true, 9), (57, true, 9), (58, true, 9), (59, true, 9), (60, true, 3), (61, true, 6), (62, true, 443), (63, true, 9), (64, true, 57), (65, true, 57), (67, true, 9), (68, true, 104), (69, true, 9), (70, true, 9), (71, true, 104), (72, true, 9), (73, true, 104), (74, true, 95), (76, true, 76), (77, true, 19), (78, true, 218), (79, true, 9), (80, true, 42), (81, true, 15), (82, true, 9), (83, true, 9), (84, true, 9), (85, true, 6), (86, true, 3), (87, true, 9), (88, true, 9), (89, true, 9), (90, true, 9), (91, true, 104), (93, true, 57), (95, true, 9), (96, true, 66), (97, true, 96), (98, true, 57), (99, true, 24), (100, true, 90), (101, true, 57), (103, true, 104), (105, true, 95), (107, true, 19), (109, true, 38), (110, true, 38), (111, true, 218), (113, true, 9), (114, true, 104), (116, true, 95), (118, true, 95), (120, true, 218), (122, true, 9), (124, true, 95), (125, true, 218), (127, true, 190), (128, true, 19), (131, true, 114), (132, true, 76), (133, true, 19), (135, true, 57), (136, true, 27), (139, true, 9), (140, true, 108), (141, true, 27), (142, true, 9), (143, true, 9), (144, true, 9), (145, true, 38), (146, true, 19), (148, true, 19), (149, true, 114), (150, true, 123), (151, true, 123), (152, true, 123), (153, true, 114), (154, true, 9), (155, false, 443), (156, false, 27), (158, true, 114), (159, true, 114), (160, false, 1517), (161, false, 361)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse5_subset r hr


end ProofLab.Erdos1011N41
