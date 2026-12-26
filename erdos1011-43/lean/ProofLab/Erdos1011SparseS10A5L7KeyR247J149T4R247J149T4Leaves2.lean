import ProofLab.Erdos1011SparseS10A5L7KeyR247J149T4R247J149T4Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t4_sparse2)
    (cert := [(13, true, 1), (52, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (141, true, 1), (145, false, 1), (149, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t4_sparse2)
    (cert := [(0, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (13, true, 24), (14, true, 24), (15, true, 60), (25, true, 1), (30, true, 1), (32, true, 1), (37, true, 24), (38, true, 24), (39, true, 12), (40, true, 24), (58, true, 348), (60, true, 1), (65, true, 1), (67, true, 1), (72, true, 84), (86, true, 1), (88, true, 22), (89, true, 23), (90, true, 24), (91, true, 16), (93, true, 84), (96, true, 1), (100, true, 24), (101, true, 7), (102, true, 23), (103, true, 24), (104, true, 7), (107, true, 1), (108, true, 24), (109, true, 16), (110, true, 23), (111, true, 22), (114, true, 84), (117, true, 24), (118, true, 36), (119, true, 24), (123, true, 84), (126, true, 24), (127, true, 12), (128, true, 24), (129, true, 24), (136, true, 1), (137, true, 41), (140, true, 24), (141, true, 24), (142, true, 24), (150, false, 348)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t4_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t4_sparse2)
    (cert := [(0, true, 431), (1, true, 178), (4, true, 408), (6, true, 52), (7, true, 213), (8, true, 201), (9, true, 69), (10, true, 431), (11, true, 195), (12, true, 342), (13, true, 408), (14, true, 339), (15, true, 68), (16, true, 23), (17, true, 23), (18, true, 23), (19, true, 23), (20, true, 23), (21, true, 23), (22, true, 23), (23, true, 23), (24, true, 23), (25, true, 238), (26, true, 23), (27, true, 23), (28, true, 23), (29, true, 23), (30, true, 238), (31, true, 23), (32, true, 238), (33, true, 23), (34, true, 23), (35, true, 23), (36, true, 23), (39, true, 340), (40, true, 136), (41, true, 23), (42, true, 23), (43, true, 23), (44, true, 23), (45, true, 23), (46, true, 23), (47, true, 23), (48, true, 23), (49, true, 23), (50, true, 11), (51, true, 12), (53, true, 23), (59, true, 408), (60, true, 238), (61, true, 23), (62, true, 23), (63, true, 23), (64, true, 23), (65, true, 238), (66, true, 23), (67, true, 238), (68, true, 23), (69, true, 23), (70, true, 23), (71, true, 23), (73, true, 68), (74, true, 408), (75, true, 23), (76, true, 23), (77, true, 23), (78, true, 23), (79, true, 23), (80, true, 23), (81, true, 23), (82, true, 23), (83, true, 23), (84, true, 23), (85, true, 23), (86, true, 170), (87, true, 68), (89, true, 102), (90, true, 431), (91, true, 181), (92, true, 23), (94, true, 408), (95, true, 68), (96, true, 238), (97, true, 23), (98, true, 23), (99, true, 23), (100, true, 66), (101, true, 58), (102, true, 170), (103, true, 408), (104, true, 12), (105, true, 23), (106, true, 45), (107, true, 193), (108, true, 431), (109, true, 135), (110, true, 148), (112, true, 23), (113, true, 23), (115, true, 272), (116, true, 204), (117, true, 247), (119, true, 229), (120, true, 17), (121, true, 6), (122, true, 408), (124, true, 68), (125, true, 23), (127, true, 68), (129, true, 408), (130, true, 23), (131, true, 23), (132, true, 23), (133, true, 23), (134, true, 23), (135, true, 23), (136, true, 238), (138, true, 431), (139, true, 431), (140, true, 431), (141, true, 431), (142, true, 408), (143, true, 23), (150, true, 408)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t4_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t4_sparse2)
    (cert := [(13, true, 1), (52, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (141, true, 1), (145, false, 1), (149, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

