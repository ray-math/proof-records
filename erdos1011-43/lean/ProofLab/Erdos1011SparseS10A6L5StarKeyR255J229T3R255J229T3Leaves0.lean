import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T3R255J229T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t3_sparse0)
    (cert := [(1, true, 110), (2, true, 100), (3, true, 110), (6, true, 10), (7, true, 110), (8, true, 110), (9, true, 110), (10, true, 110), (11, true, 110), (13, true, 110), (14, true, 105), (17, true, 110), (18, true, 10), (20, true, 55), (21, true, 55), (22, true, 55), (23, true, 10), (26, true, 10), (27, true, 10), (29, true, 10), (30, true, 10), (31, true, 80), (32, true, 40), (33, true, 590), (35, true, 55), (38, true, 55), (39, true, 55), (43, true, 10), (45, true, 10), (47, true, 10), (49, true, 10), (51, true, 10), (53, true, 120), (57, true, 66), (58, true, 66), (59, true, 33), (60, true, 55), (61, true, 55), (62, true, 55), (64, true, 110), (65, true, 66), (66, true, 66), (67, true, 33), (68, true, 11), (69, true, 121), (70, true, 10), (72, true, 10), (74, true, 10), (76, true, 10), (78, true, 120), (82, true, 10), (84, true, 10), (86, true, 10), (88, true, 120), (93, true, 10), (94, true, 10), (96, true, 120), (100, true, 5), (101, true, 5), (103, true, 120), (106, true, 50), (107, true, 70), (110, true, 10), (111, true, 45), (114, true, 110), (115, true, 110), (116, true, 100), (117, true, 110), (118, true, 110), (119, true, 110), (120, true, 110), (122, false, 590)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t3_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (15, true, 10), (16, true, 10), (20, true, 5), (21, true, 5), (22, true, 5), (32, true, 10), (34, true, 10), (35, true, 5), (36, true, 40), (38, true, 5), (39, true, 5), (54, true, 10), (57, true, 6), (58, true, 6), (59, true, 3), (60, true, 5), (61, true, 5), (62, true, 5), (64, true, 10), (65, true, 6), (66, true, 6), (67, true, 3), (68, true, 1), (69, true, 11), (79, true, 10), (90, true, 10), (98, true, 10), (102, true, 10), (107, true, 10), (111, true, 5), (113, true, 10), (114, true, 10), (115, true, 10), (117, true, 10), (118, true, 10), (119, true, 10), (122, true, 10), (123, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t3_sparse0)
    (cert := [(1, true, 60), (3, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 60), (11, true, 60), (12, true, 5), (13, true, 55), (14, true, 60), (15, true, 60), (19, true, 5), (20, true, 30), (21, true, 30), (22, true, 30), (24, true, 5), (25, true, 5), (28, true, 5), (29, true, 5), (30, true, 5), (31, true, 45), (32, true, 20), (34, true, 60), (35, true, 30), (37, true, 60), (38, true, 30), (39, true, 30), (40, true, 435), (44, true, 5), (46, true, 5), (48, true, 5), (50, true, 5), (52, true, 5), (55, true, 65), (57, true, 36), (58, true, 36), (59, true, 18), (60, true, 30), (61, true, 30), (62, true, 30), (64, true, 60), (65, true, 36), (66, true, 36), (67, true, 18), (68, true, 6), (69, true, 66), (71, true, 5), (73, true, 5), (75, true, 5), (77, true, 5), (80, true, 65), (83, true, 5), (85, true, 5), (87, true, 5), (91, true, 65), (92, true, 5), (95, true, 5), (97, true, 15), (99, true, 50), (100, true, 5), (104, true, 65), (108, true, 65), (110, true, 5), (111, true, 25), (113, true, 60), (114, true, 60), (115, true, 60), (117, true, 55), (118, true, 60), (119, true, 60), (120, true, 60), (122, true, 60), (123, true, 60), (125, false, 435)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t3_sparse0)
    (cert := [(0, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (16, true, 10), (17, true, 10), (20, true, 5), (21, true, 5), (22, true, 5), (31, true, 10), (34, true, 10), (35, true, 5), (37, true, 10), (38, true, 5), (39, true, 5), (41, true, 10), (42, true, 60), (56, true, 10), (57, true, 6), (58, true, 6), (59, true, 3), (60, true, 6), (61, true, 6), (62, true, 3), (63, true, 1), (64, true, 11), (65, true, 5), (66, true, 5), (67, true, 5), (69, true, 10), (81, true, 10), (89, true, 10), (99, true, 10), (105, true, 10), (109, true, 10), (111, true, 5), (112, true, 10), (114, true, 10), (116, true, 10), (117, true, 10), (118, true, 10), (119, true, 10), (122, true, 10), (123, true, 10), (125, true, 10), (129, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

