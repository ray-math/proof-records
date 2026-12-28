import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse0)
    (cert := [(0, true, 60), (5, true, 40), (6, true, 30), (7, true, 30), (8, true, 10), (9, true, 10), (10, true, 80), (11, true, 10), (12, true, 30), (13, true, 10), (14, true, 30), (15, true, 10), (16, true, 10), (18, true, 30), (19, true, 55), (20, true, 55), (22, true, 55), (23, true, 25), (24, true, 25), (25, true, 10), (27, true, 10), (29, true, 10), (35, true, 690), (36, true, 55), (37, true, 10), (38, true, 55), (39, true, 805), (40, true, 30), (41, true, 10), (42, true, 20), (43, true, 10), (44, true, 30), (45, true, 30), (46, true, 30), (47, true, 10), (48, true, 20), (49, true, 10), (50, true, 30), (51, true, 30), (52, true, 30), (53, true, 20), (54, true, 10), (55, true, 130), (56, true, 10), (57, true, 30), (58, true, 30), (59, true, 30), (61, true, 83), (62, true, 58), (63, true, 24), (64, true, 20), (65, true, 18), (66, true, 58), (67, true, 89), (69, true, 43), (70, true, 113), (71, true, 40), (72, true, 165), (73, true, 110), (74, true, 30), (75, true, 20), (76, true, 10), (78, true, 130), (79, true, 10), (80, true, 30), (81, true, 30), (82, true, 30), (83, true, 20), (84, true, 10), (86, true, 130), (87, true, 10), (88, true, 30), (89, true, 30), (90, true, 30), (91, true, 10), (92, true, 130), (93, true, 30), (94, true, 20), (95, true, 30), (97, true, 20), (98, true, 20), (99, true, 30), (100, true, 10), (101, true, 45), (102, true, 60), (103, true, 50), (104, true, 70), (105, true, 70), (106, true, 70), (107, true, 30), (109, true, 30), (110, true, 10), (111, true, 30), (112, true, 10), (113, true, 10), (114, true, 10), (115, true, 30), (116, true, 30), (117, true, 30), (118, true, 10), (119, true, 10), (120, true, 10), (121, true, 30), (122, true, 30), (123, true, 30), (124, true, 10), (125, true, 10), (126, true, 10), (127, true, 30), (128, true, 30), (129, true, 30), (130, true, 10), (131, true, 30), (132, true, 10), (133, true, 10), (134, true, 10), (135, true, 30), (136, true, 30), (137, true, 30), (138, true, 10), (139, true, 10), (140, true, 10), (141, true, 30), (142, true, 30), (143, true, 30), (144, true, 10), (145, true, 30), (146, true, 30), (147, true, 30), (148, true, 10), (149, false, 860), (150, false, 120), (151, false, 690), (152, false, 10)])
    (bcert := [(1252, false, 30), (1253, false, 30), (1254, false, 30), (1256, false, 30), (1257, false, 20), (1260, false, 30), (1261, false, 30), (1262, false, 30), (1268, false, 30), (1270, false, 30), (1284, false, 30), (1285, false, 20), (1286, false, 30), (1288, false, 30), (1289, false, 20), (1292, false, 30), (1293, false, 20), (1294, false, 30), (1316, false, 30), (1317, false, 20), (1318, false, 30), (1320, false, 30), (1321, false, 20), (1324, false, 30), (1325, false, 20), (1326, false, 30), (1348, false, 30), (1349, false, 20), (1350, false, 30), (1352, false, 30), (1353, false, 20), (1356, false, 30), (1357, false, 20), (1358, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse0)
    (cert := [(0, true, 65), (1, true, 45), (2, true, 20), (3, true, 45), (4, true, 20), (5, true, 85), (6, true, 40), (7, true, 65), (10, true, 105), (11, true, 20), (13, true, 20), (15, true, 5), (16, true, 5), (17, true, 15), (19, true, 85), (20, true, 85), (21, true, 20), (22, true, 85), (25, true, 5), (26, true, 20), (27, true, 5), (28, true, 20), (29, true, 5), (30, true, 85), (31, true, 85), (32, true, 85), (33, true, 10), (34, true, 10), (35, true, 1065), (36, true, 85), (37, true, 20), (38, true, 85), (39, true, 360), (41, true, 20), (42, true, 25), (43, true, 20), (47, true, 20), (48, true, 25), (49, true, 20), (53, true, 25), (54, true, 5), (55, true, 195), (56, true, 20), (60, true, 20), (61, true, 94), (62, true, 114), (63, true, 47), (64, true, 25), (65, true, 9), (66, true, 114), (67, true, 132), (68, true, 20), (69, true, 114), (70, true, 199), (71, true, 85), (72, true, 255), (73, true, 170), (75, true, 25), (77, true, 5), (78, true, 195), (79, true, 20), (83, true, 25), (85, true, 5), (86, true, 195), (87, true, 20), (91, true, 5), (92, true, 195), (94, true, 65), (96, true, 50), (98, true, 60), (100, true, 5), (101, true, 80), (102, true, 65), (103, true, 15), (104, true, 65), (105, true, 85), (106, true, 85), (107, true, 65), (108, true, 20), (149, false, 445), (150, false, 175), (151, false, 1065), (152, true, 250)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
