import ProofLab.Erdos1011SparseS10A5L7KeyR247J149T4R247J149T4Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t4_sparse1)
    (cert := [(0, true, 431), (1, true, 236), (4, true, 408), (7, true, 230), (8, true, 195), (9, true, 69), (10, true, 431), (11, true, 178), (12, true, 342), (13, true, 408), (14, true, 339), (15, true, 68), (16, true, 23), (17, true, 23), (19, true, 23), (20, true, 23), (21, true, 12), (22, true, 11), (23, true, 23), (24, true, 23), (27, true, 23), (28, true, 23), (31, true, 238), (32, true, 23), (33, true, 23), (34, true, 23), (36, true, 23), (37, true, 148), (38, true, 90), (39, true, 23), (40, true, 45), (41, true, 193), (42, true, 6), (43, true, 17), (44, true, 23), (45, true, 23), (46, true, 23), (47, true, 68), (49, true, 408), (51, true, 23), (52, true, 23), (53, true, 23), (54, true, 23), (56, true, 23), (57, true, 23), (58, true, 23), (59, true, 23), (60, true, 23), (62, true, 23), (65, true, 23), (71, true, 408), (72, true, 238), (73, true, 23), (74, true, 23), (75, true, 23), (76, true, 23), (78, true, 238), (79, true, 23), (80, true, 90), (81, true, 148), (83, true, 23), (84, true, 23), (85, true, 23), (86, true, 23), (88, true, 68), (90, true, 408), (91, true, 23), (92, true, 23), (93, true, 23), (94, true, 23), (96, true, 23), (97, true, 23), (98, true, 23), (100, true, 23), (101, true, 23), (102, true, 23), (104, true, 23), (107, true, 238), (108, true, 408), (109, true, 170), (111, true, 136), (113, true, 23), (115, true, 204), (116, true, 272), (117, true, 45), (118, true, 193), (119, true, 23), (120, true, 23), (121, true, 23), (122, true, 66), (123, true, 205), (124, true, 318), (125, true, 125), (127, true, 23), (128, true, 238), (130, true, 431), (133, true, 283), (135, true, 23), (136, true, 23), (138, true, 204), (140, true, 272), (141, true, 258), (143, true, 218), (144, true, 17), (145, true, 6), (146, true, 340), (148, true, 136), (149, true, 23), (151, true, 68), (153, true, 408), (155, true, 23), (156, true, 23), (157, true, 23), (158, true, 23), (159, true, 23), (161, true, 23), (162, true, 238), (164, true, 431), (165, true, 431), (166, true, 431), (167, true, 431), (168, true, 408), (169, true, 23), (175, true, 408)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t4_sparse1)
    (cert := [(13, true, 1), (64, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (167, true, 1), (171, false, 1), (174, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t4_sparse1)
    (cert := [(0, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (13, true, 24), (14, true, 24), (15, true, 60), (30, true, 1), (38, true, 1), (41, true, 1), (47, true, 24), (48, true, 24), (49, true, 12), (50, true, 24), (70, true, 348), (72, true, 1), (77, true, 1), (81, true, 1), (87, true, 84), (105, true, 1), (108, true, 22), (109, true, 23), (110, true, 24), (112, true, 16), (114, true, 84), (118, true, 1), (122, true, 24), (123, true, 7), (124, true, 23), (125, true, 24), (126, true, 7), (129, true, 1), (130, true, 24), (131, true, 16), (132, true, 23), (133, true, 22), (137, true, 84), (141, true, 24), (142, true, 36), (143, true, 24), (147, true, 84), (151, true, 24), (152, true, 12), (153, true, 24), (154, true, 24), (162, true, 1), (163, true, 41), (166, true, 24), (167, true, 24), (168, true, 24), (176, false, 348)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t4_sparse1)
    (cert := [(0, true, 431), (1, true, 178), (4, true, 408), (6, true, 52), (7, true, 213), (8, true, 201), (9, true, 69), (10, true, 431), (11, true, 195), (12, true, 342), (13, true, 408), (14, true, 339), (15, true, 68), (16, true, 23), (18, true, 23), (19, true, 23), (20, true, 23), (21, true, 23), (23, true, 23), (25, true, 23), (26, true, 23), (29, true, 23), (30, true, 238), (32, true, 23), (33, true, 23), (34, true, 23), (35, true, 23), (38, true, 238), (39, true, 23), (41, true, 238), (43, true, 23), (44, true, 23), (45, true, 23), (46, true, 23), (49, true, 340), (50, true, 136), (51, true, 23), (52, true, 23), (53, true, 23), (54, true, 23), (55, true, 23), (57, true, 23), (58, true, 23), (59, true, 23), (60, true, 23), (61, true, 11), (63, true, 12), (65, true, 23), (71, true, 408), (72, true, 238), (73, true, 23), (74, true, 23), (75, true, 23), (76, true, 23), (77, true, 238), (79, true, 23), (81, true, 238), (82, true, 23), (84, true, 23), (85, true, 23), (86, true, 23), (88, true, 68), (89, true, 408), (91, true, 23), (92, true, 23), (93, true, 23), (94, true, 23), (95, true, 23), (97, true, 23), (98, true, 23), (99, true, 23), (101, true, 23), (102, true, 23), (103, true, 23), (105, true, 170), (106, true, 68), (109, true, 102), (110, true, 431), (112, true, 181), (113, true, 23), (115, true, 408), (116, true, 68), (118, true, 238), (119, true, 23), (120, true, 23), (121, true, 23), (122, true, 66), (123, true, 58), (124, true, 170), (125, true, 408), (126, true, 12), (127, true, 23), (128, true, 45), (129, true, 193), (130, true, 431), (131, true, 135), (132, true, 148), (134, true, 23), (136, true, 23), (139, true, 272), (140, true, 204), (141, true, 247), (143, true, 229), (144, true, 17), (145, true, 6), (146, true, 408), (148, true, 68), (150, true, 23), (152, true, 68), (154, true, 408), (155, true, 23), (156, true, 23), (157, true, 23), (158, true, 23), (159, true, 23), (160, true, 23), (162, true, 238), (164, true, 431), (165, true, 431), (166, true, 431), (167, true, 431), (168, true, 408), (169, true, 23), (176, true, 408)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

