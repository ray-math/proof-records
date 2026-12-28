import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse13)
    (cert := [(1, true, 30), (3, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 30), (14, true, 8), (28, true, 15), (29, true, 15), (32, true, 6), (33, true, 2), (37, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (47, true, 16), (49, true, 22), (53, true, 15), (63, true, 170), (64, true, 15), (65, true, 15), (68, true, 8), (72, true, 8), (76, true, 8), (77, true, 8), (79, true, 8), (80, true, 38), (84, true, 15), (95, true, 8), (96, true, 15), (99, true, 15), (100, true, 30), (102, true, 15), (105, true, 30), (106, true, 15), (109, true, 8), (111, true, 8), (113, true, 8), (114, true, 38), (118, true, 8), (120, true, 8), (121, true, 6), (122, true, 2), (123, true, 38), (129, true, 8), (130, true, 38), (132, true, 14), (133, true, 12), (134, true, 12), (135, true, 24), (136, true, 14), (139, true, 15), (141, true, 15), (142, true, 30), (147, true, 8), (148, true, 7), (149, true, 22), (150, true, 30), (151, true, 30), (152, true, 30), (154, true, 30), (156, false, 170), (157, true, 30), (158, true, 30), (160, true, 30), (162, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse13)
    (cert := [(0, true, 450), (1, true, 270), (2, true, 390), (4, true, 270), (5, true, 150), (6, true, 450), (7, true, 420), (8, true, 300), (11, true, 45), (12, true, 30), (13, true, 30), (15, true, 134), (16, true, 30), (17, true, 30), (18, true, 30), (19, true, 30), (20, true, 30), (21, true, 30), (22, true, 30), (23, true, 30), (24, true, 30), (25, true, 30), (26, true, 30), (27, true, 150), (28, true, 60), (30, true, 210), (31, true, 30), (33, true, 134), (34, true, 30), (35, true, 30), (36, true, 30), (38, true, 134), (39, true, 30), (40, true, 30), (41, true, 30), (42, true, 134), (44, true, 134), (46, true, 134), (47, true, 390), (48, true, 18), (49, true, 146), (50, true, 30), (51, true, 30), (52, true, 30), (54, true, 210), (55, true, 30), (56, true, 30), (57, true, 30), (58, true, 30), (59, true, 30), (60, true, 30), (61, true, 30), (62, true, 30), (63, true, 2990), (64, true, 210), (66, true, 210), (67, true, 30), (68, true, 134), (69, true, 30), (70, true, 30), (71, true, 30), (72, true, 134), (73, true, 30), (74, true, 30), (75, true, 30), (76, true, 134), (78, true, 134), (79, true, 134), (80, true, 554), (81, true, 30), (82, true, 30), (83, true, 30), (85, true, 210), (86, true, 30), (87, true, 30), (88, true, 30), (89, true, 30), (90, true, 30), (91, true, 30), (92, true, 30), (93, true, 15), (94, true, 15), (95, true, 134), (97, true, 210), (98, true, 390), (99, true, 240), (101, true, 210), (103, true, 300), (104, true, 60), (106, true, 210), (107, true, 60), (108, true, 30), (109, true, 134), (110, true, 134), (112, true, 134), (114, true, 554), (115, true, 30), (116, true, 30), (117, true, 30), (118, true, 134), (119, true, 134), (121, true, 134), (123, true, 554), (124, true, 30), (125, true, 30), (126, true, 30), (127, true, 128), (128, true, 6), (130, true, 554), (131, true, 286), (132, true, 152), (134, true, 116), (135, true, 226), (136, true, 24), (137, true, 304), (138, true, 30), (139, true, 210), (140, true, 180), (141, true, 30), (142, true, 240), (143, true, 180), (144, true, 30), (145, true, 30), (146, true, 30), (147, true, 134), (148, true, 76), (149, true, 450), (150, true, 450), (151, true, 450), (152, true, 316), (153, true, 405), (154, true, 150), (155, true, 30), (156, false, 2990), (157, true, 420), (158, true, 420), (159, true, 420), (160, true, 420), (161, true, 420)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse13_subset r hr


end ProofLab.Erdos1011N41
