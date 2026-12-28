import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse100

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf200 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse100)
    (cert := [(0, true, 12), (1, true, 60), (2, true, 60), (3, true, 48), (4, true, 60), (5, true, 60), (8, true, 60), (9, true, 54), (10, true, 60), (11, true, 60), (12, true, 45), (13, true, 60), (14, true, 50), (21, true, 6), (27, true, 6), (30, true, 110), (33, true, 110), (35, true, 110), (41, true, 6), (44, true, 6), (47, true, 6), (49, true, 6), (57, true, 3), (58, true, 3), (59, true, 60), (60, true, 50), (63, true, 60), (64, true, 10), (65, true, 40), (66, true, 60), (67, true, 30), (68, true, 20), (72, true, 6), (75, true, 6), (78, true, 6), (81, true, 6), (82, true, 60), (83, true, 10), (84, true, 40), (86, true, 60), (87, true, 50), (89, true, 60), (90, true, 30), (91, true, 20), (95, true, 6), (98, true, 6), (101, true, 6), (103, true, 6), (108, true, 220), (111, true, 6), (113, true, 220), (118, true, 110), (121, true, 220), (122, true, 110), (126, true, 6), (128, true, 6), (131, true, 6), (134, true, 6), (135, true, 6), (139, true, 6), (140, true, 49), (143, true, 60), (144, true, 60), (145, true, 15), (146, true, 60), (148, true, 60), (149, true, 60), (150, false, 50), (151, false, 1214)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse100_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf201 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse100)
    (cert := [(0, true, 57), (1, true, 3), (6, true, 54), (7, true, 57), (8, true, 57), (10, true, 57), (11, true, 57), (14, true, 57), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 51), (21, true, 9), (22, true, 57), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (28, true, 117), (29, true, 114), (31, true, 3), (32, true, 114), (34, true, 114), (36, true, 3), (37, true, 3), (38, true, 57), (39, true, 42), (40, true, 18), (42, true, 3), (43, true, 3), (45, true, 117), (46, true, 3), (48, true, 117), (50, true, 117), (51, true, 789), (52, true, 3), (53, true, 3), (54, true, 3), (55, true, 3), (56, true, 117), (61, true, 114), (62, true, 3), (64, true, 114), (66, true, 114), (69, true, 3), (70, true, 3), (71, true, 117), (73, true, 3), (74, true, 3), (75, true, 117), (76, true, 3), (77, true, 117), (79, true, 54), (80, true, 9), (81, true, 54), (83, true, 114), (85, true, 3), (86, true, 19), (87, true, 19), (88, true, 76), (89, true, 57), (90, true, 57), (92, true, 3), (93, true, 3), (94, true, 117), (96, true, 3), (97, true, 3), (99, true, 117), (100, true, 3), (102, true, 117), (104, true, 117), (105, true, 3), (106, true, 19), (107, true, 133), (108, true, 76), (109, true, 3), (110, true, 117), (112, true, 133), (113, true, 38), (114, true, 57), (115, true, 76), (116, true, 133), (117, true, 19), (118, true, 19), (119, true, 19), (120, true, 228), (122, true, 57), (123, true, 57), (124, true, 3), (125, true, 117), (127, true, 36), (128, true, 48), (129, true, 33), (130, true, 3), (132, true, 117), (133, true, 117), (136, true, 117), (137, true, 3), (138, true, 54), (141, true, 54), (142, true, 57), (145, true, 57), (146, true, 57), (147, false, 1143), (148, true, 57), (149, true, 57), (152, false, 456), (153, false, 789)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse100_subset r hr


end ProofLab.Erdos1011N41
