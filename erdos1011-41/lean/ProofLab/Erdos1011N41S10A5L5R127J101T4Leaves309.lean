import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse309

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf618 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse309)
    (cert := [(0, true, 50), (1, true, 50), (2, true, 50), (6, true, 50), (7, true, 50), (8, true, 50), (10, true, 50), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 14), (19, true, 38), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 6), (25, true, 46), (28, true, 25), (31, true, 2), (33, true, 25), (36, true, 25), (37, true, 2), (38, true, 2), (39, true, 38), (40, true, 14), (41, true, 2), (42, true, 2), (43, true, 4), (44, true, 48), (45, true, 2), (46, true, 50), (47, true, 2), (51, true, 28), (52, true, 24), (53, true, 484), (54, true, 226), (56, true, 50), (58, true, 2), (59, true, 50), (60, true, 50), (61, true, 50), (63, true, 50), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 52), (69, true, 25), (71, true, 2), (72, true, 25), (75, true, 25), (76, true, 2), (77, true, 2), (79, true, 52), (80, true, 2), (81, true, 2), (82, true, 52), (84, true, 2), (85, true, 52), (87, true, 52), (89, true, 25), (90, true, 2), (91, true, 25), (93, true, 25), (95, true, 2), (96, true, 2), (97, true, 52), (98, true, 2), (99, true, 2), (100, true, 52), (102, true, 2), (103, true, 52), (105, true, 52), (108, true, 2), (109, true, 25), (110, true, 50), (112, true, 2), (113, true, 52), (114, true, 25), (115, true, 25), (117, true, 25), (119, true, 50), (120, true, 25), (126, true, 2), (127, true, 52), (128, true, 52), (130, true, 2), (131, true, 52), (133, true, 52), (135, true, 44), (136, true, 8), (139, true, 2), (140, true, 23), (141, true, 50), (142, true, 50), (143, true, 48), (144, true, 50), (145, true, 50), (147, false, 484), (148, false, 226), (150, true, 150), (151, true, 50), (152, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse309_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf619 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse309)
    (cert := [(0, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 30), (17, true, 42), (24, true, 12), (25, true, 12), (26, true, 12), (27, true, 6), (28, true, 12), (29, true, 12), (30, true, 18), (32, true, 8), (33, true, 12), (34, true, 22), (35, true, 12), (36, true, 30), (40, true, 42), (43, true, 42), (46, true, 12), (48, true, 12), (49, true, 12), (50, true, 6), (51, true, 42), (53, true, 180), (55, true, 168), (57, true, 30), (62, true, 408), (68, true, 42), (69, true, 42), (70, true, 156), (73, true, 42), (74, true, 12), (75, true, 30), (78, true, 42), (83, true, 42), (86, true, 42), (88, true, 42), (89, true, 42), (92, true, 42), (94, true, 42), (97, true, 42), (101, true, 42), (104, true, 42), (106, true, 42), (107, true, 142), (111, true, 84), (113, true, 42), (114, true, 4), (116, true, 80), (118, true, 42), (121, true, 56), (122, true, 28), (123, true, 12), (124, true, 12), (125, true, 18), (127, true, 42), (129, true, 42), (132, true, 42), (134, true, 42), (137, true, 42), (138, true, 21), (141, true, 12), (142, true, 12), (144, true, 12), (145, true, 12), (147, false, 180), (148, true, 168), (149, false, 30), (150, false, 408), (151, false, 142), (152, false, 156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse309_subset r hr


end ProofLab.Erdos1011N41
