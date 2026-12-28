import ProofLab.Erdos1011N41S10A6L5StarR1023J485T1Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1023J485t1_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse1)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 14), (4, true, 14), (15, true, 35), (18, true, 8), (20, true, 8), (21, true, 43), (24, true, 35), (28, true, 8), (30, true, 4), (31, true, 3), (32, true, 6), (33, true, 6), (36, true, 7), (38, true, 14), (40, true, 14), (41, true, 30), (42, true, 24), (43, true, 3), (44, true, 24), (45, true, 14), (46, true, 6), (47, true, 27), (68, true, 7), (69, true, 4), (71, true, 2), (73, true, 6), (75, true, 6), (76, true, 6), (88, true, 7), (89, true, 6), (90, true, 6), (92, true, 2), (93, true, 4), (97, true, 6), (103, true, 1), (104, true, 5), (105, true, 1), (106, true, 6), (107, true, 6), (109, true, 2), (110, true, 4), (112, true, 6), (117, true, 7), (118, true, 6), (119, true, 6), (120, true, 4), (121, true, 2), (124, true, 6), (126, true, 1), (127, true, 3), (128, true, 2), (129, true, 1), (131, true, 6), (133, true, 7), (134, true, 2), (135, true, 4), (136, true, 6), (138, true, 3), (139, true, 1), (140, true, 8), (142, true, 8), (143, true, 8), (144, true, 8), (145, true, 8), (146, true, 8), (147, true, 8), (148, true, 8), (149, true, 8), (150, true, 8), (151, true, 8), (152, true, 8), (153, true, 43), (154, true, 8), (156, false, 35), (157, true, 8), (158, true, 51), (159, false, 35)])
    (bcert := [(102, false, 7), (108, false, 7), (116, false, 7), (612, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1023J485t1_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse1)
    (cert := [(0, true, 350), (1, true, 550), (3, true, 588), (4, true, 588), (5, true, 200), (6, true, 200), (7, true, 200), (8, true, 200), (9, true, 150), (10, true, 50), (11, true, 150), (12, true, 50), (13, true, 100), (14, true, 100), (15, true, 4848), (16, true, 200), (17, true, 200), (18, true, 550), (19, true, 200), (20, true, 550), (21, true, 550), (22, true, 200), (23, true, 200), (25, true, 256), (26, true, 200), (27, true, 200), (29, true, 350), (31, true, 494), (32, true, 238), (34, true, 126), (35, true, 112), (36, true, 294), (37, true, 8758), (38, true, 588), (39, true, 200), (40, true, 588), (41, true, 939), (42, true, 901), (43, true, 19), (44, true, 901), (45, true, 588), (46, true, 238), (47, true, 1120), (48, true, 200), (49, true, 200), (50, true, 200), (51, true, 200), (52, true, 200), (53, true, 200), (54, true, 200), (55, true, 200), (56, true, 200), (57, true, 200), (58, true, 200), (59, true, 200), (60, true, 200), (61, true, 200), (62, true, 200), (63, true, 200), (64, true, 200), (65, true, 200), (66, true, 200), (67, true, 494), (70, true, 438), (72, true, 238), (74, true, 126), (75, true, 112), (77, true, 238), (78, true, 200), (79, true, 200), (80, true, 200), (81, true, 200), (82, true, 200), (83, true, 200), (84, true, 200), (85, true, 200), (86, true, 200), (87, true, 200), (88, true, 494), (89, true, 438), (91, true, 238), (93, true, 98), (94, true, 98), (95, true, 42), (96, true, 224), (97, true, 14), (98, true, 200), (99, true, 200), (100, true, 200), (101, true, 200), (102, true, 494), (106, true, 438), (107, true, 238), (108, true, 112), (111, true, 126), (113, true, 14), (114, true, 224), (115, true, 200), (116, true, 494), (118, true, 438), (119, true, 238), (122, true, 238), (123, true, 126), (125, true, 112), (126, true, 494), (130, true, 238), (132, true, 294), (135, true, 238), (137, true, 238), (138, true, 119), (139, true, 56), (140, true, 350), (141, true, 350), (142, true, 350), (143, true, 350), (144, true, 200), (145, true, 550), (146, true, 550), (147, true, 550), (148, true, 550), (149, true, 550), (150, true, 550), (151, true, 550), (152, true, 550), (153, true, 550), (154, true, 350), (155, true, 200), (156, false, 4848), (157, true, 550), (158, true, 1100), (159, true, 256), (160, false, 8758)])
    (bcert := [(102, false, 294), (108, false, 294), (116, false, 294), (612, false, 294)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
