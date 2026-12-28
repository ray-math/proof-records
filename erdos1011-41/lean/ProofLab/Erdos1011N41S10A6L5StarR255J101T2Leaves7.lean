import ProofLab.Erdos1011N41S10A6L5StarR255J101T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7)
    (cert := [(0, true, 12), (1, true, 34), (2, true, 34), (3, true, 46), (4, true, 34), (5, true, 34), (6, true, 34), (7, true, 12), (8, true, 12), (10, true, 4), (11, true, 8), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 12), (20, true, 2), (21, true, 10), (22, true, 12), (23, true, 12), (24, true, 12), (26, true, 12), (29, true, 12), (30, true, 2), (31, true, 10), (32, true, 12), (35, true, 12), (37, true, 12), (38, true, 12), (39, true, 12), (40, true, 12), (41, true, 12), (42, true, 12), (43, true, 6), (44, true, 6), (45, true, 8), (47, true, 4), (48, true, 12), (49, true, 12), (50, true, 12), (51, true, 360), (54, true, 12), (55, true, 34), (56, true, 168), (58, true, 12), (59, true, 46), (61, true, 12), (63, true, 12), (64, true, 12), (65, true, 34), (66, true, 156), (67, true, 46), (68, true, 34), (71, true, 12), (73, true, 12), (75, true, 12), (76, true, 122), (77, true, 12), (79, true, 12), (81, true, 12), (84, true, 12), (85, true, 12), (88, true, 12), (89, true, 12), (91, true, 12), (93, true, 12), (95, true, 34), (96, true, 34), (98, true, 34), (100, true, 12), (101, true, 46), (102, true, 46), (103, true, 46), (104, true, 46), (105, true, 46), (107, true, 46), (109, true, 12), (111, true, 12), (112, true, 34), (114, true, 12), (115, true, 34), (117, true, 12), (120, true, 12), (122, true, 12), (123, true, 12), (125, true, 12), (127, true, 12), (129, true, 12), (132, true, 12), (134, true, 12), (136, true, 12), (138, true, 17), (139, true, 46), (140, true, 46), (141, true, 46), (142, true, 46), (143, true, 46), (144, true, 34), (145, true, 12), (149, true, 46), (150, true, 276), (151, false, 122), (152, true, 202), (153, true, 80), (155, false, 360), (156, true, 202)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7)
    (cert := [(0, true, 12), (1, true, 74), (2, true, 74), (3, true, 86), (4, true, 74), (5, true, 74), (6, true, 74), (7, true, 12), (9, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 8), (19, true, 4), (20, true, 12), (22, true, 12), (23, true, 12), (24, true, 12), (25, true, 12), (27, true, 4), (28, true, 8), (30, true, 12), (33, true, 6), (34, true, 6), (35, true, 12), (36, true, 12), (38, true, 12), (39, true, 12), (40, true, 12), (41, true, 12), (42, true, 12), (44, true, 12), (46, true, 12), (48, true, 12), (49, true, 12), (50, true, 12), (52, true, 74), (53, true, 12), (57, true, 12), (59, true, 86), (60, true, 12), (62, true, 12), (64, true, 12), (65, true, 74), (67, true, 86), (68, true, 74), (69, true, 276), (70, true, 12), (72, true, 12), (74, true, 12), (76, true, 202), (78, true, 12), (80, true, 12), (82, true, 12), (83, true, 12), (86, true, 12), (87, true, 12), (90, true, 12), (92, true, 12), (94, true, 12), (95, true, 74), (96, true, 74), (97, true, 74), (99, true, 12), (101, true, 86), (102, true, 86), (103, true, 86), (104, true, 86), (105, true, 86), (106, true, 288), (107, true, 86), (108, true, 12), (110, true, 12), (112, true, 74), (113, true, 12), (115, true, 74), (116, true, 12), (118, true, 10), (119, true, 2), (121, true, 12), (124, true, 12), (126, true, 12), (128, true, 12), (130, true, 12), (131, true, 12), (133, true, 2), (135, true, 10), (137, true, 12), (138, true, 37), (139, true, 86), (140, true, 86), (141, true, 86), (142, true, 86), (143, true, 86), (144, true, 74), (145, true, 12), (149, true, 86), (150, true, 804), (151, false, 202), (152, true, 86), (153, true, 436), (155, true, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_subset r hr


end ProofLab.Erdos1011N41
