import ProofLab.Erdos1011N41S10A6L5StarR1023J485T1Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1023J485t1_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse3)
    (cert := [(0, true, 248), (1, true, 194), (2, true, 194), (3, true, 194), (4, true, 64), (5, true, 260), (6, true, 260), (7, true, 54), (8, true, 54), (9, true, 54), (10, true, 54), (11, true, 54), (12, true, 54), (13, true, 54), (14, true, 3412), (15, true, 54), (16, true, 194), (17, true, 1996), (18, true, 54), (19, true, 1222), (22, true, 54), (23, true, 54), (24, true, 54), (25, true, 54), (26, true, 54), (27, true, 194), (29, true, 130), (30, true, 120), (31, true, 66), (35, true, 130), (36, true, 260), (37, true, 260), (38, true, 54), (39, true, 462), (40, true, 396), (41, true, 60), (42, true, 396), (43, true, 260), (44, true, 12), (45, true, 402), (46, true, 54), (47, true, 54), (48, true, 54), (49, true, 54), (50, true, 54), (51, true, 24), (52, true, 30), (53, true, 54), (54, true, 54), (55, true, 54), (56, true, 54), (57, true, 54), (58, true, 54), (59, true, 54), (60, true, 54), (61, true, 54), (62, true, 54), (63, true, 54), (64, true, 32), (65, true, 22), (67, true, 2), (68, true, 128), (69, true, 54), (70, true, 120), (71, true, 120), (73, true, 66), (74, true, 66), (78, true, 54), (79, true, 54), (80, true, 54), (81, true, 54), (82, true, 54), (83, true, 54), (84, true, 54), (85, true, 54), (86, true, 54), (87, true, 130), (89, true, 54), (91, true, 120), (94, true, 120), (95, true, 28), (96, true, 38), (99, true, 66), (100, true, 54), (101, true, 32), (102, true, 22), (103, true, 54), (104, true, 4), (105, true, 126), (107, true, 54), (108, true, 120), (109, true, 120), (110, true, 66), (113, true, 66), (114, true, 6), (115, true, 124), (117, true, 54), (119, true, 120), (121, true, 120), (122, true, 66), (127, true, 66), (128, true, 58), (129, true, 72), (131, true, 34), (133, true, 32), (135, true, 130), (136, true, 120), (138, true, 56), (139, true, 10), (140, true, 33), (141, true, 64), (142, true, 248), (143, true, 54), (144, true, 248), (145, true, 248), (146, true, 248), (147, true, 248), (148, true, 248), (149, true, 248), (150, true, 248), (151, true, 248), (152, true, 2244), (153, true, 248), (154, true, 1470), (155, true, 248), (156, true, 194), (157, true, 54), (158, true, 3412), (159, false, 1996), (160, false, 1222), (161, true, 194)])
    (bcert := [(102, false, 130), (108, false, 130), (116, false, 130), (612, false, 130)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1023J485t1_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse3)
    (cert := [(0, true, 34), (1, true, 34), (2, true, 34), (4, true, 34), (5, true, 52), (6, true, 52), (17, true, 144), (20, true, 34), (21, true, 178), (28, true, 34), (29, true, 26), (30, true, 18), (32, true, 12), (33, true, 6), (34, true, 26), (36, true, 52), (37, true, 52), (39, true, 105), (40, true, 87), (41, true, 9), (42, true, 87), (43, true, 52), (44, true, 18), (45, true, 96), (66, true, 26), (70, true, 18), (71, true, 18), (72, true, 2), (73, true, 16), (75, true, 8), (76, true, 2), (77, true, 8), (88, true, 26), (90, true, 16), (91, true, 2), (92, true, 10), (93, true, 8), (95, true, 18), (97, true, 8), (98, true, 10), (106, true, 26), (108, true, 18), (109, true, 18), (111, true, 18), (112, true, 18), (114, true, 8), (115, true, 10), (116, true, 8), (118, true, 18), (120, true, 18), (123, true, 18), (124, true, 6), (125, true, 6), (126, true, 6), (130, true, 26), (131, true, 14), (132, true, 4), (134, true, 26), (136, true, 18), (137, true, 18), (140, true, 9), (141, true, 8), (142, true, 34), (143, true, 34), (144, true, 34), (145, true, 34), (146, true, 34), (147, true, 34), (149, true, 34), (150, true, 34), (151, true, 34), (152, true, 178), (153, true, 34), (154, true, 34), (155, true, 34), (156, true, 34), (159, false, 144), (160, true, 212)])
    (bcert := [(102, false, 26), (108, false, 26), (116, false, 26), (612, false, 26)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
