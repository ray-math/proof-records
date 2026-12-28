import ProofLab.Erdos1011N41S10A6L5StarR1023J485T1Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1023J485t1_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse5)
    (cert := [(0, true, 472), (1, true, 454), (2, true, 143), (3, true, 622), (4, true, 622), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 554), (14, true, 454), (15, true, 454), (16, true, 18), (17, true, 454), (18, true, 18), (19, true, 454), (21, true, 18), (22, true, 18), (23, true, 18), (24, true, 18), (25, true, 18), (27, true, 454), (29, true, 311), (31, true, 168), (34, true, 186), (35, true, 133), (36, true, 178), (37, true, 622), (38, true, 622), (39, true, 1158), (40, true, 1008), (41, true, 75), (42, true, 1008), (43, true, 622), (44, true, 168), (45, true, 1101), (46, true, 18), (47, true, 18), (48, true, 18), (49, true, 18), (50, true, 18), (51, true, 18), (52, true, 18), (53, true, 18), (54, true, 18), (55, true, 18), (56, true, 18), (57, true, 18), (58, true, 18), (59, true, 18), (60, true, 18), (61, true, 18), (62, true, 18), (63, true, 18), (64, true, 18), (65, true, 100), (66, true, 211), (70, true, 168), (71, true, 168), (72, true, 18), (73, true, 186), (76, true, 186), (77, true, 18), (78, true, 18), (79, true, 18), (80, true, 18), (81, true, 18), (82, true, 18), (83, true, 18), (84, true, 18), (85, true, 18), (87, true, 311), (89, true, 168), (91, true, 168), (93, true, 18), (94, true, 186), (96, true, 27), (98, true, 159), (99, true, 18), (100, true, 18), (101, true, 18), (102, true, 25), (104, true, 286), (105, true, 168), (108, true, 168), (109, true, 18), (110, true, 46), (111, true, 38), (112, true, 102), (114, true, 167), (115, true, 19), (116, true, 261), (118, true, 50), (120, true, 168), (121, true, 10), (122, true, 158), (123, true, 18), (125, true, 186), (128, true, 186), (129, true, 25), (131, true, 286), (132, true, 168), (134, true, 311), (136, true, 75), (137, true, 93), (139, true, 186), (141, true, 84), (142, true, 143), (143, true, 472), (144, true, 472), (145, true, 472), (146, true, 472), (147, true, 18), (148, true, 472), (149, true, 472), (150, true, 472), (151, true, 472), (152, true, 472), (153, true, 472), (154, true, 472), (155, true, 472), (156, true, 472), (157, true, 454), (158, true, 18), (159, true, 454), (160, true, 454), (161, true, 454), (162, false, 554), (163, true, 454)])
    (bcert := [(102, false, 311), (108, false, 311), (116, false, 311), (612, false, 311)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1023J485t1_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse5)
    (cert := [(0, true, 50), (1, true, 50), (2, true, 50), (3, true, 68), (4, true, 68), (13, true, 50), (17, true, 50), (19, true, 50), (20, true, 50), (26, true, 50), (28, true, 34), (30, true, 18), (32, true, 14), (33, true, 4), (35, true, 24), (36, true, 10), (37, true, 68), (38, true, 68), (39, true, 129), (40, true, 111), (41, true, 9), (42, true, 111), (43, true, 68), (44, true, 18), (45, true, 120), (66, true, 2), (67, true, 32), (68, true, 16), (69, true, 2), (71, true, 18), (73, true, 8), (74, true, 10), (75, true, 12), (76, true, 6), (86, true, 30), (88, true, 4), (90, true, 18), (92, true, 18), (95, true, 18), (97, true, 4), (98, true, 14), (102, true, 4), (103, true, 30), (106, true, 18), (107, true, 18), (113, true, 18), (115, true, 18), (117, true, 34), (119, true, 18), (121, true, 18), (124, true, 6), (126, true, 12), (127, true, 18), (130, true, 34), (133, true, 18), (134, true, 2), (135, true, 32), (138, true, 18), (139, true, 8), (140, true, 10), (141, true, 9), (142, true, 16), (143, true, 50), (145, true, 50), (146, true, 50), (147, true, 50), (148, true, 50), (149, true, 50), (150, true, 50), (151, true, 50), (152, true, 50), (153, true, 50), (154, true, 50), (155, true, 50), (156, true, 50), (157, true, 50), (160, true, 50), (161, true, 100), (162, true, 50)])
    (bcert := [(102, false, 34), (108, false, 34), (116, false, 34), (612, false, 34)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
