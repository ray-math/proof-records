import ProofLab.Erdos1011SparseS10A7L5EdgeRemainingB1R255J229T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t3_sparse0)
    (cert := [(8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (15, true, 56), (21, true, 8), (22, true, 8), (32, true, 32), (33, true, 32), (35, true, 32), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 8), (51, true, 32), (52, true, 472), (54, true, 32), (56, true, 32), (57, true, 80), (65, true, 64), (68, true, 36), (69, true, 60), (71, true, 9), (72, true, 9), (73, true, 78), (75, true, 33), (76, true, 41), (77, true, 56), (78, true, 10), (79, true, 13), (80, true, 93), (82, true, 27), (83, true, 91), (90, true, 64), (95, true, 64), (99, true, 64), (101, true, 8), (102, true, 8), (104, true, 8), (105, true, 8), (106, true, 8), (107, true, 8), (108, true, 8), (109, true, 8), (111, true, 64), (115, true, 128), (116, true, 8), (117, true, 8), (118, true, 8), (119, true, 8), (120, true, 32), (121, true, 32), (127, true, 8), (130, true, 8), (132, false, 80), (133, false, 472)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t3_sparse0)
    (cert := [(0, true, 294), (1, true, 268), (2, true, 254), (3, true, 274), (5, true, 10), (8, true, 16), (9, true, 30), (10, true, 10), (11, true, 284), (12, true, 278), (13, true, 264), (14, true, 284), (16, true, 294), (17, true, 294), (18, true, 294), (19, true, 294), (20, true, 294), (21, true, 294), (22, true, 294), (23, true, 294), (24, true, 294), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 142), (33, true, 142), (34, true, 10), (35, true, 142), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (44, true, 71), (50, true, 10), (51, true, 142), (53, true, 284), (54, true, 142), (55, true, 10), (56, true, 142), (57, true, 56), (58, true, 10), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 71), (66, true, 4), (67, true, 6), (68, true, 142), (69, true, 198), (70, true, 86), (71, true, 142), (72, true, 142), (73, true, 142), (74, true, 10), (76, true, 284), (79, true, 152), (80, true, 208), (81, true, 66), (83, true, 284), (86, true, 10), (87, true, 10), (88, true, 71), (91, true, 10), (92, true, 10), (93, true, 71), (96, true, 10), (97, true, 71), (100, true, 10), (103, true, 71), (110, true, 71), (113, true, 142), (114, true, 213), (116, true, 10), (122, true, 71), (123, true, 71), (124, true, 16), (125, true, 30), (126, true, 10), (127, true, 284), (128, true, 284), (129, true, 284), (130, true, 284), (131, true, 10), (132, false, 56), (133, true, 284)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t3_sparse0)
    (cert := [(0, true, 40), (1, true, 40), (4, true, 10), (6, true, 40), (7, true, 40), (11, true, 40), (12, true, 40), (13, true, 40), (14, true, 40), (15, true, 20), (16, true, 40), (17, true, 40), (18, true, 40), (19, true, 40), (20, true, 40), (21, true, 40), (22, true, 40), (23, true, 40), (24, true, 40), (32, true, 30), (33, true, 30), (35, true, 30), (44, true, 20), (47, true, 40), (51, true, 30), (52, true, 410), (54, true, 30), (56, true, 30), (65, true, 60), (68, true, 52), (69, true, 29), (70, true, 9), (71, true, 45), (72, true, 45), (75, true, 35), (76, true, 75), (77, true, 20), (80, true, 17), (81, true, 73), (82, true, 7), (83, true, 47), (84, true, 3), (85, true, 17), (90, true, 60), (95, true, 60), (99, true, 60), (103, true, 20), (104, true, 40), (111, true, 60), (115, true, 120), (116, true, 30), (120, true, 30), (121, true, 30), (125, true, 40), (126, true, 40), (127, true, 40), (130, true, 30), (134, false, 410)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t3_sparse0)
    (cert := [(0, true, 20), (1, true, 20), (4, true, 20), (6, true, 20), (7, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 20), (21, true, 20), (22, true, 20), (23, true, 20), (24, true, 20), (32, true, 10), (33, true, 10), (35, true, 10), (47, true, 5), (51, true, 10), (53, true, 20), (54, true, 10), (56, true, 10), (64, true, 5), (68, true, 12), (69, true, 12), (70, true, 6), (71, true, 12), (72, true, 12), (73, true, 6), (75, true, 2), (76, true, 22), (79, true, 10), (80, true, 10), (81, true, 10), (83, true, 20), (89, true, 5), (94, true, 5), (98, true, 5), (104, true, 5), (110, true, 5), (112, true, 20), (114, true, 5), (122, true, 5), (123, true, 5), (125, true, 20), (126, true, 20), (127, true, 20), (134, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

