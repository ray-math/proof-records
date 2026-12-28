import ProofLab.Erdos1011N41S10A5L7R501J149T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 5 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 5 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t5_sparse0)
    (cert := [(4, true, 20), (5, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (11, true, 14), (12, true, 14), (13, true, 17), (14, true, 3), (15, true, 3), (16, true, 20), (17, true, 17), (19, true, 20), (20, true, 6), (21, true, 6), (24, true, 20), (25, true, 20), (31, true, 6), (44, true, 200), (48, true, 40), (51, true, 6), (54, true, 6), (57, true, 14), (58, true, 18), (59, true, 14), (60, true, 4), (61, true, 2), (62, true, 6), (63, true, 2), (64, true, 10), (65, true, 14), (66, true, 20), (69, true, 40), (72, true, 20), (73, true, 20), (74, true, 20), (75, true, 20), (76, true, 40), (78, true, 20), (79, true, 20), (80, true, 20), (81, true, 20), (82, true, 80), (98, true, 6), (101, true, 6), (104, true, 18), (106, true, 14), (107, true, 14), (148, true, 6), (151, true, 14), (152, true, 20), (155, true, 20), (158, false, 200)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 5 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 5 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t5_sparse0)
    (cert := [(0, true, 2410), (1, true, 1199), (2, true, 1219), (3, true, 112), (6, true, 2522), (7, true, 104), (8, true, 2522), (9, true, 1964), (10, true, 372), (11, true, 2522), (13, true, 2336), (14, true, 1674), (16, true, 2150), (17, true, 848), (18, true, 186), (19, true, 62), (20, true, 1199), (21, true, 1137), (22, true, 62), (23, true, 186), (25, true, 922), (26, true, 186), (27, true, 186), (28, true, 186), (29, true, 186), (30, true, 1199), (32, true, 186), (33, true, 186), (34, true, 186), (35, true, 186), (36, true, 186), (37, true, 186), (38, true, 186), (39, true, 186), (40, true, 186), (41, true, 186), (42, true, 186), (43, true, 186), (45, true, 2336), (46, true, 186), (47, true, 186), (49, true, 922), (50, true, 186), (51, true, 1199), (52, true, 186), (53, true, 186), (55, true, 1199), (56, true, 186), (57, true, 124), (58, true, 2336), (59, true, 1137), (60, true, 1199), (62, true, 1199), (65, true, 1075), (66, true, 2522), (67, true, 186), (68, true, 186), (70, true, 922), (71, true, 186), (72, true, 1108), (74, true, 632), (75, true, 476), (77, true, 922), (78, true, 1108), (80, true, 430), (81, true, 492), (83, true, 984), (84, true, 2336), (85, true, 186), (86, true, 186), (87, true, 186), (88, true, 186), (89, true, 186), (90, true, 186), (91, true, 186), (92, true, 186), (93, true, 186), (94, true, 186), (95, true, 186), (96, true, 186), (97, true, 186), (98, true, 1199), (99, true, 186), (100, true, 186), (101, true, 1137), (102, true, 62), (103, true, 186), (105, true, 2522), (107, true, 1075), (108, true, 186), (109, true, 186), (110, true, 186), (111, true, 186), (112, true, 186), (113, true, 21), (114, true, 165), (115, true, 186), (116, true, 186), (117, true, 186), (118, true, 186), (119, true, 186), (120, true, 112), (121, true, 74), (122, true, 186), (123, true, 186), (124, true, 22), (125, true, 164), (126, true, 186), (127, true, 186), (128, true, 186), (129, true, 186), (130, true, 186), (131, true, 30), (132, true, 156), (133, true, 186), (134, true, 186), (135, true, 186), (136, true, 186), (137, true, 186), (138, true, 186), (139, true, 186), (140, true, 186), (141, true, 186), (142, true, 186), (143, true, 186), (144, true, 186), (145, true, 186), (146, true, 30), (147, true, 156), (149, true, 922), (150, true, 277), (152, true, 2522), (153, true, 2522), (154, true, 1600), (155, true, 2522), (156, true, 2336), (157, true, 186), (158, true, 2336)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
