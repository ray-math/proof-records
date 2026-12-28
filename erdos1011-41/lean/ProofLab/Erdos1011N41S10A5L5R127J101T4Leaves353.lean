import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse353

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf706 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse353)
    (cert := [(1, true, 60), (2, true, 60), (3, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 50), (15, true, 18), (21, true, 6), (22, true, 12), (23, true, 60), (24, true, 50), (26, true, 60), (27, true, 10), (28, true, 40), (29, true, 60), (30, true, 30), (31, true, 20), (34, true, 18), (39, true, 12), (41, true, 6), (43, true, 6), (44, true, 12), (46, true, 18), (47, true, 60), (48, true, 18), (51, true, 60), (53, true, 60), (57, true, 18), (58, true, 1270), (61, true, 110), (64, true, 110), (66, true, 110), (70, true, 18), (74, true, 18), (77, true, 18), (79, true, 18), (80, true, 10), (81, true, 60), (82, true, 40), (84, true, 50), (85, true, 60), (86, true, 30), (87, true, 60), (88, true, 20), (91, true, 18), (96, true, 18), (98, true, 18), (101, true, 18), (106, true, 220), (108, true, 6), (109, true, 12), (113, true, 220), (115, true, 110), (118, true, 220), (119, true, 110), (122, true, 18), (124, true, 18), (126, true, 18), (128, true, 18), (131, true, 18), (132, true, 18), (133, true, 37), (136, true, 60), (137, true, 60), (138, true, 60), (139, true, 60), (140, true, 60), (142, true, 60), (145, false, 18), (148, true, 120), (150, false, 1270)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse353_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf707 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse353)
    (cert := [(0, true, 8), (1, true, 30), (2, true, 30), (3, true, 38), (4, true, 38), (5, true, 38), (7, true, 38), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 46), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 6), (20, true, 2), (21, true, 20), (22, true, 26), (24, true, 19), (25, true, 8), (28, true, 19), (31, true, 19), (32, true, 8), (33, true, 8), (35, true, 46), (36, true, 2), (37, true, 6), (38, true, 8), (40, true, 30), (41, true, 16), (42, true, 8), (43, true, 46), (45, true, 46), (47, true, 38), (48, true, 502), (49, true, 38), (50, true, 8), (51, true, 38), (52, true, 38), (53, true, 394), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 46), (59, true, 394), (60, true, 19), (62, true, 8), (63, true, 19), (65, true, 19), (67, true, 356), (68, true, 8), (69, true, 8), (71, true, 46), (72, true, 8), (73, true, 8), (75, true, 46), (76, true, 8), (77, true, 46), (78, true, 46), (81, true, 19), (83, true, 8), (84, true, 19), (88, true, 19), (89, true, 8), (90, true, 8), (92, true, 46), (93, true, 8), (94, true, 8), (95, true, 46), (97, true, 8), (98, true, 12), (99, true, 4), (100, true, 30), (102, true, 46), (103, true, 8), (104, true, 38), (105, true, 19), (107, true, 8), (110, true, 46), (111, true, 19), (112, true, 19), (114, true, 19), (116, true, 19), (117, true, 38), (120, true, 8), (121, true, 46), (123, true, 46), (125, true, 8), (126, true, 30), (127, true, 16), (129, true, 46), (130, true, 46), (134, true, 8), (135, true, 11), (136, true, 38), (137, true, 38), (138, true, 38), (139, true, 38), (140, true, 38), (142, true, 38), (144, false, 356), (145, false, 502), (148, true, 470), (149, true, 38), (150, true, 394)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse353_subset r hr


end ProofLab.Erdos1011N41
