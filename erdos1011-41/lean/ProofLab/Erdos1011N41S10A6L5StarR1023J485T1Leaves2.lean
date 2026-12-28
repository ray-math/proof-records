import ProofLab.Erdos1011N41S10A6L5StarR1023J485T1Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1023J485t1_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse2)
    (cert := [(0, true, 280), (1, true, 232), (5, true, 290), (6, true, 290), (7, true, 48), (8, true, 48), (9, true, 48), (10, true, 48), (11, true, 48), (12, true, 48), (13, true, 30), (14, true, 18), (15, true, 1817), (17, true, 48), (20, true, 48), (21, true, 232), (23, true, 48), (24, true, 232), (25, true, 232), (26, true, 48), (27, true, 48), (28, true, 87), (29, true, 48), (30, true, 48), (32, true, 232), (34, true, 145), (37, true, 106), (38, true, 58), (40, true, 145), (42, true, 232), (43, true, 290), (44, true, 290), (45, true, 48), (46, true, 498), (47, true, 440), (48, true, 53), (49, true, 440), (50, true, 290), (51, true, 10), (52, true, 445), (53, true, 48), (54, true, 8), (55, true, 40), (56, true, 48), (57, true, 48), (58, true, 48), (59, true, 48), (60, true, 48), (61, true, 22), (62, true, 26), (63, true, 48), (64, true, 48), (65, true, 48), (66, true, 48), (67, true, 48), (68, true, 48), (69, true, 42), (70, true, 6), (71, true, 48), (72, true, 14), (73, true, 34), (74, true, 48), (75, true, 145), (77, true, 48), (78, true, 106), (80, true, 106), (83, true, 22), (84, true, 36), (86, true, 58), (88, true, 48), (89, true, 48), (90, true, 48), (91, true, 48), (92, true, 48), (93, true, 48), (94, true, 48), (95, true, 48), (96, true, 48), (98, true, 145), (99, true, 48), (101, true, 106), (103, true, 106), (104, true, 58), (106, true, 58), (108, true, 48), (109, true, 48), (110, true, 48), (112, true, 145), (114, true, 48), (116, true, 106), (118, true, 106), (119, true, 58), (122, true, 29), (123, true, 29), (126, true, 145), (127, true, 48), (130, true, 106), (133, true, 106), (134, true, 58), (136, true, 29), (138, true, 29), (140, true, 145), (141, true, 58), (143, true, 87), (144, true, 58), (146, true, 106), (148, true, 58), (149, true, 29), (150, true, 87), (151, true, 280), (152, true, 280), (153, true, 280), (154, true, 280), (155, true, 48), (156, true, 280), (157, true, 280), (158, true, 280), (159, true, 280), (160, true, 280), (161, true, 280), (162, true, 280), (163, true, 280), (164, true, 280), (165, true, 232), (166, true, 48), (167, false, 1817), (168, true, 232), (169, true, 464), (170, true, 87), (171, true, 232)])
    (bcert := [(102, false, 145), (108, false, 145), (116, false, 145), (612, false, 145)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1023J485t1_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse2)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 14), (6, true, 14), (16, true, 47), (18, true, 47), (19, true, 34), (22, true, 5), (31, true, 8), (33, true, 7), (35, true, 2), (36, true, 4), (39, true, 6), (41, true, 7), (43, true, 14), (44, true, 14), (46, true, 30), (47, true, 24), (48, true, 3), (49, true, 24), (50, true, 14), (51, true, 6), (52, true, 27), (75, true, 2), (76, true, 5), (79, true, 6), (80, true, 2), (81, true, 4), (82, true, 6), (85, true, 3), (87, true, 3), (97, true, 7), (100, true, 6), (102, true, 6), (105, true, 6), (107, true, 6), (111, true, 6), (113, true, 1), (115, true, 6), (117, true, 6), (120, true, 6), (121, true, 6), (124, true, 1), (125, true, 5), (126, true, 1), (128, true, 1), (129, true, 5), (131, true, 2), (132, true, 4), (135, true, 6), (137, true, 6), (139, true, 7), (142, true, 6), (144, true, 7), (145, true, 6), (147, true, 6), (149, true, 3), (150, true, 1), (151, true, 8), (153, true, 8), (154, true, 8), (155, true, 8), (156, true, 8), (157, true, 8), (158, true, 8), (159, true, 8), (160, true, 8), (161, true, 42), (162, true, 8), (163, true, 13), (164, true, 8), (165, true, 8), (167, true, 47), (168, false, 34), (169, false, 5), (170, false, 47)])
    (bcert := [(102, false, 7), (108, false, 7), (116, false, 7), (612, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
