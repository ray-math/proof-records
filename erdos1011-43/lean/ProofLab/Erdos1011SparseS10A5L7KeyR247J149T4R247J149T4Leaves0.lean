import ProofLab.Erdos1011SparseS10A5L7KeyR247J149T4R247J149T4Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t4_sparse0)
    (cert := [(0, true, 8), (3, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (15, true, 8), (16, true, 8), (17, true, 20), (29, true, 1), (35, true, 1), (37, true, 1), (42, true, 8), (43, true, 4), (44, true, 8), (45, true, 8), (62, true, 116), (64, true, 1), (69, true, 1), (71, true, 1), (76, true, 28), (91, true, 1), (93, true, 8), (94, true, 6), (95, true, 7), (96, true, 8), (101, true, 28), (103, true, 1), (107, true, 8), (109, true, 8), (110, true, 6), (111, true, 7), (114, true, 1), (115, true, 7), (116, true, 7), (117, true, 7), (118, true, 8), (121, true, 28), (124, true, 8), (125, true, 12), (126, true, 8), (129, true, 28), (132, true, 4), (133, true, 8), (134, true, 8), (136, true, 8), (143, true, 1), (144, true, 13), (146, true, 8), (148, true, 8), (149, true, 8), (155, false, 116)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t4_sparse0)
    (cert := [(0, true, 431), (2, true, 109), (5, true, 342), (7, true, 98), (8, true, 282), (10, true, 224), (11, true, 69), (12, true, 431), (13, true, 126), (14, true, 408), (15, true, 408), (16, true, 339), (17, true, 68), (18, true, 23), (19, true, 23), (20, true, 5), (21, true, 18), (22, true, 23), (23, true, 23), (24, true, 23), (25, true, 23), (26, true, 23), (27, true, 23), (28, true, 66), (29, true, 172), (30, true, 23), (31, true, 23), (32, true, 23), (33, true, 23), (34, true, 68), (35, true, 170), (36, true, 23), (37, true, 238), (38, true, 23), (39, true, 23), (40, true, 23), (41, true, 23), (43, true, 68), (44, true, 408), (46, true, 23), (47, true, 23), (48, true, 23), (49, true, 23), (50, true, 23), (51, true, 23), (52, true, 23), (53, true, 23), (54, true, 23), (55, true, 23), (57, true, 23), (63, true, 408), (64, true, 238), (65, true, 23), (66, true, 23), (67, true, 23), (68, true, 23), (69, true, 238), (70, true, 23), (71, true, 238), (72, true, 23), (73, true, 23), (74, true, 23), (75, true, 23), (77, true, 408), (78, true, 68), (79, true, 23), (80, true, 23), (81, true, 23), (82, true, 23), (83, true, 23), (84, true, 23), (85, true, 23), (86, true, 23), (87, true, 23), (88, true, 11), (89, true, 12), (90, true, 23), (91, true, 236), (92, true, 2), (95, true, 168), (96, true, 363), (98, true, 183), (99, true, 23), (100, true, 136), (102, true, 340), (103, true, 238), (104, true, 23), (105, true, 23), (106, true, 23), (109, true, 431), (111, true, 170), (112, true, 113), (113, true, 23), (114, true, 238), (115, true, 193), (116, true, 193), (117, true, 193), (118, true, 135), (119, true, 23), (120, true, 23), (122, true, 272), (123, true, 204), (124, true, 339), (126, true, 137), (127, true, 23), (128, true, 272), (130, true, 204), (131, true, 23), (132, true, 68), (136, true, 408), (137, true, 23), (138, true, 23), (139, true, 23), (140, true, 23), (141, true, 23), (142, true, 23), (143, true, 238), (145, true, 431), (146, true, 431), (147, true, 431), (148, true, 431), (149, true, 408), (150, true, 23), (155, true, 408)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t4_sparse0)
    (cert := [(15, true, 1), (56, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (148, true, 1), (152, false, 1), (154, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t4_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (4, true, 4), (5, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (12, true, 4), (14, true, 2), (15, true, 4), (16, true, 4), (17, true, 10), (42, true, 4), (43, true, 4), (44, true, 4), (45, true, 2), (62, true, 58), (76, true, 14), (94, true, 4), (95, true, 4), (97, true, 4), (98, true, 2), (101, true, 14), (107, true, 2), (108, true, 4), (110, true, 4), (111, true, 4), (115, true, 4), (116, true, 4), (117, true, 4), (118, true, 2), (121, true, 14), (124, true, 4), (125, true, 6), (126, true, 4), (129, true, 14), (133, true, 4), (134, true, 4), (135, true, 2), (136, true, 4), (144, true, 7), (146, true, 4), (148, true, 4), (156, false, 58)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

