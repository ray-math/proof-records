import ProofLab.Erdos1011SparseS10A6L7EdgeKeyR255J149T2R255J149T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R255J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 255 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 255 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R255J149t2_sparse0)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (8, true, 1), (11, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 3), (20, true, 1), (21, true, 3), (22, true, 3), (23, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (51, true, 2), (56, true, 23), (68, true, 4), (76, true, 1), (77, true, 1), (78, true, 2), (79, true, 2), (80, true, 2), (84, true, 4), (86, true, 2), (87, true, 2), (92, true, 1), (93, true, 1), (94, true, 3), (95, true, 1), (101, true, 4), (103, true, 4), (106, true, 1), (107, true, 2), (108, true, 1), (110, true, 8), (122, true, 2), (125, true, 1), (126, true, 1), (127, true, 1), (128, true, 2), (129, true, 1), (132, false, 2), (134, false, 23)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R255J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 255 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 255 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R255J149t2_sparse0)
    (cert := [(3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (10, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (17, true, 10), (19, true, 10), (20, true, 10), (21, true, 40), (22, true, 10), (23, true, 10), (57, true, 10), (61, true, 30), (76, true, 12), (77, true, 12), (78, true, 26), (79, true, 25), (80, true, 25), (81, true, 1), (82, true, 1), (86, true, 25), (87, true, 25), (88, true, 1), (89, true, 1), (92, true, 14), (93, true, 14), (94, true, 10), (95, true, 40), (109, true, 10), (111, true, 10), (112, true, 10), (113, true, 10), (114, true, 10), (124, true, 25), (128, true, 10), (134, true, 10), (135, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R255J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 255 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 255 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R255J149t2_sparse0)
    (cert := [(2, true, 196), (5, true, 364), (7, true, 385), (9, true, 91), (10, true, 189), (11, true, 140), (12, true, 385), (13, true, 77), (16, true, 217), (17, true, 385), (18, true, 224), (19, true, 749), (20, true, 364), (21, true, 364), (22, true, 749), (23, true, 385), (24, true, 385), (25, true, 21), (26, true, 21), (27, true, 21), (28, true, 21), (29, true, 21), (30, true, 21), (31, true, 7), (32, true, 14), (33, true, 21), (34, true, 21), (35, true, 21), (36, true, 21), (37, true, 21), (38, true, 21), (39, true, 21), (40, true, 21), (41, true, 21), (45, true, 211), (46, true, 21), (47, true, 21), (48, true, 21), (49, true, 21), (50, true, 21), (51, true, 364), (52, true, 21), (57, true, 385), (58, true, 21), (59, true, 21), (60, true, 21), (62, true, 364), (63, true, 21), (64, true, 21), (65, true, 21), (66, true, 21), (67, true, 21), (69, true, 211), (70, true, 21), (71, true, 21), (72, true, 21), (73, true, 21), (74, true, 21), (75, true, 21), (76, true, 364), (77, true, 364), (79, true, 364), (80, true, 364), (83, true, 21), (85, true, 211), (86, true, 364), (87, true, 364), (90, true, 21), (91, true, 21), (94, true, 728), (96, true, 21), (97, true, 21), (98, true, 21), (99, true, 21), (100, true, 174), (102, true, 37), (104, true, 211), (105, true, 21), (106, true, 116), (107, true, 95), (109, true, 211), (111, true, 364), (114, true, 364), (115, true, 21), (116, true, 21), (117, true, 21), (118, true, 21), (119, true, 21), (120, true, 7), (121, true, 14), (123, true, 211), (124, true, 153), (125, true, 364), (126, true, 385), (127, true, 364), (128, true, 728), (129, true, 364), (130, true, 21), (132, false, 364), (134, true, 385), (135, true, 364)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R255J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 255 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 255 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R255J149t2_sparse0)
    (cert := [(19, true, 1), (22, true, 1), (51, true, 1), (53, true, 1), (54, true, 1), (55, true, 1), (128, true, 1), (132, false, 1), (133, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

