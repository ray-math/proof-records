import ProofLab.Erdos1011SparseS10A5L7KeyR247J149T2R247J149T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 2 ++ [⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 2 ++ [⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t2_sparse0)
    (cert := [(0, true, 7), (1, true, 14), (2, true, 14), (3, true, 58), (5, true, 8), (7, true, 22), (12, true, 14), (13, true, 22), (14, true, 14), (16, true, 14), (17, true, 14), (19, true, 14), (20, true, 14), (22, true, 7), (23, true, 14), (25, true, 7), (27, true, 14), (28, true, 14), (31, true, 7), (32, true, 7), (33, true, 7), (34, true, 7), (35, true, 14), (38, true, 7), (39, true, 207), (42, true, 14), (43, true, 7), (44, true, 36), (49, true, 14), (50, true, 8), (52, true, 6), (53, true, 7), (54, true, 6), (55, true, 1), (56, true, 7), (57, true, 7), (58, true, 21), (61, true, 2), (63, true, 12), (64, true, 7), (69, true, 7), (70, true, 6), (72, true, 22), (74, true, 7), (75, true, 7), (77, true, 21), (81, true, 14), (85, true, 22), (86, true, 6), (88, true, 10), (90, true, 4), (94, true, 12), (95, true, 16), (97, true, 8), (98, true, 7), (99, true, 7), (100, true, 21), (104, true, 7), (106, true, 21), (108, true, 7), (109, true, 21), (112, true, 14), (115, true, 7), (116, true, 7), (118, true, 14), (120, true, 14), (121, true, 14), (122, true, 14), (123, false, 14), (124, false, 22), (125, false, 207), (126, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 2 ++ [⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 2 ++ [⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t2_sparse0)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (5, true, 20), (7, true, 202), (12, true, 20), (13, true, 20), (14, true, 20), (16, true, 20), (17, true, 202), (19, true, 20), (20, true, 20), (21, true, 50), (23, true, 70), (27, true, 70), (29, true, 70), (35, true, 20), (36, true, 20), (37, true, 10), (38, true, 20), (39, true, 330), (42, true, 70), (45, true, 142), (46, true, 202), (47, true, 202), (48, true, 70), (50, true, 20), (51, true, 42), (52, true, 8), (58, true, 70), (61, true, 70), (70, true, 62), (72, true, 78), (77, true, 70), (80, true, 70), (84, true, 62), (86, true, 78), (87, true, 182), (90, true, 70), (92, true, 54), (94, true, 20), (95, true, 12), (96, true, 54), (100, true, 70), (106, true, 50), (107, true, 20), (109, true, 70), (112, true, 20), (113, true, 10), (114, true, 20), (115, true, 20), (117, true, 35), (118, true, 20), (120, true, 20), (121, true, 20), (122, true, 20), (123, false, 252), (124, false, 70), (125, false, 330), (126, true, 546)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 2 ++ [⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 2 ++ [⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t2_sparse0)
    (cert := [(0, true, 2), (2, true, 12), (4, true, 10), (6, true, 12), (7, true, 12), (9, true, 12), (12, true, 12), (14, true, 12), (15, true, 12), (19, true, 12), (20, true, 12), (21, true, 2), (23, true, 12), (24, true, 2), (26, true, 4), (27, true, 10), (29, true, 14), (35, true, 12), (36, true, 2), (40, true, 12), (42, true, 14), (48, true, 14), (50, true, 12), (51, true, 2), (59, true, 6), (60, true, 8), (62, true, 12), (63, true, 2), (65, true, 30), (72, true, 20), (73, true, 8), (78, true, 10), (79, true, 4), (80, true, 2), (81, true, 12), (82, true, 2), (86, true, 26), (90, true, 14), (93, true, 4), (94, true, 12), (95, true, 12), (102, true, 10), (103, true, 4), (105, true, 2), (107, true, 12), (110, true, 2), (111, true, 12), (112, true, 2), (113, true, 12), (117, true, 7), (120, true, 12), (121, true, 12), (122, true, 12), (123, false, 14), (124, false, 14), (125, true, 12), (126, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 2 ++ [⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 2 ++ [⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t2_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (7, true, 10), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 4), (14, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (23, true, 6), (27, true, 6), (30, true, 6), (37, true, 6), (40, true, 6), (41, true, 6), (44, true, 16), (49, true, 6), (50, true, 6), (59, true, 6), (61, true, 4), (62, true, 2), (66, true, 10), (67, true, 8), (68, true, 10), (71, true, 12), (76, true, 6), (81, true, 6), (83, true, 2), (85, true, 10), (89, true, 6), (91, true, 4), (94, true, 4), (95, true, 4), (97, true, 4), (101, true, 6), (105, true, 6), (111, true, 6), (115, true, 6), (117, true, 3), (118, true, 6), (119, true, 6), (122, true, 6), (123, false, 6), (124, false, 10), (125, true, 6), (126, true, 28), (127, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

