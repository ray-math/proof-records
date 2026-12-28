import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse332

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf664 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse332)
    (cert := [(3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (14, true, 10), (15, true, 4), (16, true, 4), (21, true, 10), (23, true, 4), (24, true, 4), (25, true, 22), (27, true, 22), (28, true, 22), (32, true, 12), (33, true, 6), (38, true, 12), (39, true, 2), (40, true, 4), (42, true, 18), (44, true, 18), (45, true, 158), (46, true, 22), (47, true, 88), (48, true, 22), (49, true, 22), (51, true, 22), (55, true, 18), (56, true, 22), (58, true, 22), (61, true, 22), (62, true, 44), (67, true, 18), (70, true, 18), (72, true, 18), (73, true, 14), (75, true, 4), (76, true, 22), (79, true, 22), (81, true, 22), (84, true, 18), (87, true, 18), (89, true, 18), (91, true, 18), (93, true, 22), (95, true, 22), (98, true, 18), (101, true, 44), (102, true, 22), (103, true, 44), (106, true, 22), (108, true, 18), (110, true, 18), (113, true, 18), (114, true, 18), (117, true, 18), (118, true, 7), (119, true, 4), (122, true, 22), (123, true, 22), (124, true, 22), (126, true, 22), (127, true, 22), (129, false, 158), (130, true, 22), (131, true, 22), (132, false, 22), (133, true, 22), (134, true, 88), (135, true, 22), (137, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse332_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf665 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse332)
    (cert := [(0, true, 30), (1, true, 38), (2, true, 38), (6, true, 38), (7, true, 38), (8, true, 38), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 8), (15, true, 46), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 28), (22, true, 14), (24, true, 4), (25, true, 19), (26, true, 8), (27, true, 19), (29, true, 19), (30, true, 8), (31, true, 8), (34, true, 46), (35, true, 8), (36, true, 8), (37, true, 22), (38, true, 10), (39, true, 14), (41, true, 8), (42, true, 46), (43, true, 46), (45, true, 502), (46, true, 38), (49, true, 394), (50, true, 8), (51, true, 38), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 46), (56, true, 394), (57, true, 38), (58, true, 38), (59, true, 8), (60, true, 19), (63, true, 38), (64, true, 356), (65, true, 8), (66, true, 8), (67, true, 46), (68, true, 8), (69, true, 8), (70, true, 46), (71, true, 8), (72, true, 46), (74, true, 46), (77, true, 19), (78, true, 8), (80, true, 19), (81, true, 19), (82, true, 8), (83, true, 8), (84, true, 46), (85, true, 8), (86, true, 8), (87, true, 46), (88, true, 8), (89, true, 46), (90, true, 22), (91, true, 24), (92, true, 8), (94, true, 19), (95, true, 19), (96, true, 19), (97, true, 8), (98, true, 46), (99, true, 38), (100, true, 19), (104, true, 19), (105, true, 38), (107, true, 8), (108, true, 46), (109, true, 46), (111, true, 2), (112, true, 6), (113, true, 46), (114, true, 8), (115, true, 38), (116, true, 46), (120, true, 8), (121, true, 11), (122, true, 38), (124, true, 38), (125, true, 38), (126, true, 38), (127, true, 38), (129, false, 502), (130, true, 38), (131, true, 394), (133, true, 38), (135, true, 394), (136, true, 57), (137, true, 19), (138, false, 356)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse332_subset r hr


end ProofLab.Erdos1011N41
