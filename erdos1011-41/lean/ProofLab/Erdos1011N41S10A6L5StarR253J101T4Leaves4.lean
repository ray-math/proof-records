import ProofLab.Erdos1011N41S10A6L5StarR253J101T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t4_sparse4)
    (cert := [(1, true, 12), (2, true, 14), (3, true, 2), (4, true, 14), (6, true, 14), (7, true, 2), (8, true, 14), (9, true, 12), (10, true, 14), (11, true, 14), (12, true, 2), (14, true, 14), (15, true, 14), (38, true, 12), (39, true, 8), (40, true, 4), (43, true, 14), (46, true, 12), (67, true, 12), (68, true, 12), (69, true, 14), (70, true, 14), (71, true, 84), (72, true, 14), (77, true, 14), (80, true, 2), (81, true, 10), (103, true, 70), (108, true, 12), (112, true, 2), (113, true, 2), (114, true, 22), (116, true, 12), (117, true, 6), (118, true, 14), (119, true, 6), (120, true, 14), (122, true, 14), (124, true, 14), (125, true, 14), (126, true, 14), (127, true, 28), (130, true, 2), (131, true, 10), (134, true, 4), (135, true, 22), (139, true, 10), (140, true, 10), (154, true, 5), (155, true, 2), (157, true, 14), (158, true, 14), (159, true, 14), (160, true, 14), (161, true, 12), (163, true, 28), (165, true, 98), (170, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 4 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t4_sparse4)
    (cert := [(0, true, 120), (1, true, 24), (2, true, 18), (4, true, 138), (5, true, 134), (6, true, 134), (8, true, 134), (9, true, 56), (10, true, 138), (11, true, 134), (12, true, 82), (13, true, 4), (14, true, 138), (15, true, 138), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 2), (23, true, 2), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 67), (39, true, 4), (40, true, 63), (41, true, 4), (42, true, 4), (44, true, 4), (45, true, 4), (46, true, 67), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 4), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 4), (66, true, 4), (67, true, 67), (68, true, 67), (69, true, 134), (70, true, 138), (72, true, 146), (73, true, 4), (74, true, 4), (75, true, 146), (76, true, 4), (78, true, 4), (79, true, 4), (80, true, 8), (81, true, 59), (82, true, 4), (83, true, 4), (84, true, 4), (85, true, 4), (86, true, 4), (87, true, 4), (88, true, 4), (89, true, 4), (90, true, 4), (91, true, 4), (92, true, 8), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 4), (97, true, 4), (98, true, 4), (99, true, 4), (100, true, 4), (101, true, 4), (102, true, 4), (104, true, 134), (105, true, 134), (106, true, 138), (107, true, 67), (109, true, 4), (110, true, 4), (111, true, 59), (112, true, 134), (113, true, 4), (115, true, 67), (117, true, 130), (118, true, 71), (121, true, 4), (123, true, 4), (128, true, 134), (129, true, 4), (130, true, 67), (132, true, 4), (133, true, 114), (134, true, 87), (136, true, 4), (137, true, 4), (138, true, 4), (141, true, 4), (142, true, 4), (143, true, 4), (144, true, 4), (145, true, 4), (146, true, 4), (147, true, 4), (148, true, 4), (149, true, 4), (150, true, 4), (151, true, 4), (152, true, 4), (153, true, 4), (156, true, 67), (157, true, 134), (158, true, 134), (160, true, 138), (161, true, 134), (162, true, 4), (163, true, 272), (165, true, 146), (166, false, 4), (167, true, 146), (168, false, 4), (169, false, 8), (170, true, 406)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
