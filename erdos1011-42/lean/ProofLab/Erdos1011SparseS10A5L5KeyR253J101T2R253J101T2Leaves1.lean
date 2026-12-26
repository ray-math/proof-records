import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T2R253J101T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t2_sparse1)
    (cert := [(1, true, 5), (2, true, 30), (3, true, 30), (8, true, 30), (11, true, 30), (14, true, 30), (17, true, 30), (18, true, 30), (19, true, 30), (21, true, 30), (22, true, 30), (25, true, 30), (27, true, 6), (28, true, 24), (43, true, 25), (46, true, 30), (51, true, 30), (53, true, 30), (66, true, 25), (68, true, 240), (71, true, 30), (79, true, 30), (80, true, 30), (82, true, 30), (83, true, 30), (84, true, 6), (85, true, 6), (87, true, 36), (88, true, 12), (89, true, 6), (90, true, 6), (97, true, 20), (98, true, 5), (106, true, 15), (108, true, 10), (113, true, 15), (115, true, 10), (118, true, 25), (122, true, 20), (124, true, 5), (126, true, 30), (131, true, 60), (134, true, 30), (137, true, 30), (138, true, 10), (139, true, 5), (142, true, 25), (144, true, 30), (145, true, 30), (146, true, 30), (147, true, 30), (149, false, 240)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t2_sparse1)
    (cert := [(0, true, 6), (4, true, 10), (9, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (23, true, 4), (25, true, 5), (26, true, 5), (29, true, 4), (31, true, 4), (33, true, 2), (34, true, 2), (35, true, 2), (37, true, 2), (38, true, 4), (41, true, 2), (42, true, 2), (43, true, 10), (44, true, 5), (47, true, 80), (52, true, 5), (53, true, 5), (56, true, 4), (59, true, 4), (61, true, 4), (62, true, 4), (63, true, 4), (66, true, 14), (69, true, 20), (70, true, 5), (72, true, 20), (73, true, 10), (74, true, 10), (75, true, 10), (77, true, 4), (78, true, 5), (81, true, 5), (82, true, 10), (83, true, 5), (88, true, 10), (89, true, 5), (91, true, 4), (93, true, 4), (94, true, 4), (98, true, 14), (100, true, 2), (101, true, 2), (103, true, 4), (104, true, 4), (109, true, 14), (112, true, 4), (114, true, 8), (116, true, 6), (118, true, 4), (119, true, 10), (121, true, 14), (125, true, 5), (130, true, 5), (131, true, 10), (140, true, 4), (141, true, 1), (142, true, 10), (143, true, 10), (144, true, 10), (145, true, 10), (147, true, 10), (148, true, 30), (149, true, 20), (150, false, 20), (151, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t2_sparse1)
    (cert := [(0, true, 18), (5, true, 18), (6, true, 9), (7, true, 9), (9, true, 18), (10, true, 18), (14, true, 18), (15, true, 18), (17, true, 18), (18, true, 18), (20, true, 9), (25, true, 18), (28, true, 18), (40, true, 18), (45, true, 6), (46, true, 12), (48, true, 18), (49, true, 90), (52, true, 18), (54, true, 16), (55, true, 2), (67, true, 18), (70, true, 18), (78, true, 18), (82, true, 36), (83, true, 18), (85, true, 20), (86, true, 14), (88, true, 2), (99, true, 18), (110, true, 18), (116, true, 18), (119, true, 18), (120, true, 18), (125, true, 8), (127, true, 10), (128, true, 2), (129, true, 4), (131, true, 20), (132, true, 10), (133, true, 18), (135, true, 2), (136, true, 20), (138, true, 9), (142, true, 9), (143, true, 9), (145, true, 18), (146, true, 9), (147, true, 18), (151, true, 18), (152, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t2_sparse1)
    (cert := [(0, true, 40), (4, true, 40), (9, true, 40), (12, true, 15), (13, true, 15), (14, true, 40), (15, true, 40), (17, true, 40), (18, true, 40), (19, true, 40), (20, true, 25), (24, true, 2), (25, true, 20), (28, true, 20), (30, true, 2), (32, true, 2), (33, true, 2), (36, true, 2), (39, true, 2), (40, true, 34), (42, true, 8), (46, true, 20), (48, true, 40), (50, true, 40), (52, true, 20), (55, true, 20), (57, true, 2), (58, true, 2), (60, true, 2), (62, true, 2), (64, true, 2), (65, true, 4), (67, true, 38), (69, true, 50), (70, true, 10), (71, true, 10), (72, true, 80), (73, true, 40), (74, true, 40), (75, true, 40), (76, true, 2), (78, true, 20), (81, true, 20), (82, true, 40), (83, true, 20), (85, true, 40), (88, true, 20), (91, true, 2), (92, true, 2), (95, true, 2), (96, true, 18), (99, true, 24), (100, true, 2), (102, true, 2), (105, true, 2), (107, true, 12), (110, true, 30), (111, true, 2), (116, true, 34), (117, true, 8), (118, true, 21), (119, true, 21), (120, true, 40), (123, true, 2), (125, true, 20), (131, true, 60), (140, true, 2), (141, true, 18), (142, true, 40), (143, true, 40), (144, true, 38), (145, true, 40), (146, true, 15), (147, true, 40), (148, true, 120), (149, true, 50), (150, false, 80), (151, true, 40), (152, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

