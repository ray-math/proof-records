import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse31

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf62 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse31)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 21), (6, true, 21), (7, true, 42), (10, true, 42), (11, true, 42), (12, true, 42), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (19, true, 4), (20, true, 46), (21, true, 4), (23, true, 4), (25, true, 4), (28, true, 4), (29, true, 46), (33, true, 21), (34, true, 4), (35, true, 21), (36, true, 21), (37, true, 4), (38, true, 4), (40, true, 46), (42, true, 4), (44, true, 4), (46, true, 46), (48, true, 4), (50, true, 46), (51, true, 16), (52, true, 30), (54, true, 16), (55, true, 42), (58, true, 4), (59, true, 4), (60, true, 4), (62, true, 4), (63, true, 46), (64, true, 21), (65, true, 4), (66, true, 21), (67, true, 21), (68, true, 4), (69, true, 4), (71, true, 46), (72, true, 4), (73, true, 4), (75, true, 46), (77, true, 4), (78, true, 46), (80, true, 38), (81, true, 8), (84, true, 21), (85, true, 4), (88, true, 21), (89, true, 21), (90, true, 4), (92, true, 4), (93, true, 46), (95, true, 4), (97, true, 4), (99, true, 46), (102, true, 4), (103, true, 46), (107, true, 22), (108, true, 24), (110, true, 4), (112, true, 42), (114, true, 21), (115, true, 4), (116, true, 46), (117, true, 21), (118, true, 21), (119, true, 21), (122, true, 42), (123, true, 21), (125, true, 4), (128, true, 46), (130, true, 4), (131, true, 42), (133, true, 4), (135, true, 46), (136, true, 22), (137, true, 24), (141, true, 30), (142, true, 6), (143, true, 10), (144, true, 4), (145, true, 17), (148, true, 42), (149, true, 42), (150, true, 38), (151, true, 42), (153, true, 42), (154, false, 16), (156, false, 329), (158, false, 421), (159, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse31_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf63 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse31)
    (cert := [(0, true, 50), (1, true, 4), (3, true, 50), (5, true, 50), (7, true, 50), (8, true, 46), (9, true, 50), (10, true, 50), (11, true, 50), (12, true, 50), (13, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (20, true, 54), (22, true, 4), (24, true, 4), (26, true, 4), (27, true, 4), (30, true, 30), (31, true, 24), (32, true, 25), (34, true, 4), (35, true, 25), (36, true, 25), (37, true, 4), (39, true, 4), (40, true, 54), (41, true, 4), (43, true, 4), (45, true, 54), (47, true, 4), (49, true, 54), (51, true, 44), (53, true, 10), (54, true, 190), (55, true, 50), (56, true, 25), (57, true, 25), (58, true, 4), (59, true, 4), (60, true, 4), (61, true, 4), (63, true, 54), (64, true, 25), (65, true, 4), (66, true, 25), (67, true, 25), (68, true, 4), (70, true, 4), (71, true, 54), (72, true, 4), (74, true, 4), (75, true, 54), (76, true, 4), (78, true, 54), (79, true, 2), (80, true, 46), (82, true, 6), (83, true, 25), (86, true, 4), (87, true, 25), (89, true, 25), (91, true, 4), (92, true, 4), (94, true, 54), (96, true, 4), (98, true, 4), (100, true, 54), (101, true, 4), (104, true, 54), (105, true, 24), (106, true, 30), (109, true, 4), (111, true, 25), (113, true, 50), (115, true, 4), (116, true, 54), (118, true, 25), (120, true, 25), (121, true, 25), (122, true, 50), (124, true, 25), (126, true, 4), (127, true, 54), (129, true, 16), (130, true, 38), (132, true, 4), (134, true, 54), (138, true, 18), (139, true, 36), (140, true, 14), (142, true, 40), (144, true, 4), (145, true, 21), (146, true, 46), (147, true, 50), (150, true, 50), (151, true, 50), (153, true, 100), (154, false, 190), (156, false, 630), (158, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse31_subset r hr


end ProofLab.Erdos1011N41
