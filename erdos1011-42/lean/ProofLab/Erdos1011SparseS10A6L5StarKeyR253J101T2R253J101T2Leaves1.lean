import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T2R253J101T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R253J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R253J101t2_sparse1)
    (cert := [(0, true, 12), (2, true, 12), (4, true, 12), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 12), (13, true, 12), (14, true, 6), (15, true, 12), (17, true, 12), (19, true, 12), (20, true, 12), (22, true, 5), (25, true, 5), (33, true, 12), (34, true, 12), (37, true, 5), (39, true, 5), (41, true, 5), (43, true, 12), (45, true, 156), (57, true, 24), (59, true, 5), (64, true, 5), (65, true, 7), (67, true, 12), (68, true, 7), (69, true, 3), (70, true, 2), (71, true, 3), (72, true, 7), (74, true, 10), (75, true, 12), (83, true, 24), (88, true, 12), (89, true, 12), (94, true, 24), (96, true, 12), (97, true, 12), (99, true, 24), (103, true, 48), (105, true, 5), (107, true, 12), (108, true, 2), (109, true, 2), (110, true, 12), (111, true, 1), (116, true, 5), (117, true, 7), (118, true, 12), (119, true, 12), (120, true, 12), (121, true, 12), (122, true, 12), (124, true, 12), (125, false, 156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R253J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R253J101t2_sparse1)
    (cert := [(1, true, 45), (2, true, 90), (3, true, 90), (6, true, 90), (9, true, 45), (10, true, 45), (11, true, 45), (12, true, 90), (13, true, 90), (14, true, 45), (15, true, 10), (16, true, 45), (17, true, 45), (18, true, 90), (21, true, 7), (23, true, 50), (27, true, 50), (28, true, 7), (29, true, 7), (30, true, 7), (31, true, 7), (32, true, 7), (33, true, 76), (35, true, 31), (37, true, 50), (39, true, 50), (42, true, 50), (43, true, 90), (46, true, 677), (47, true, 587), (50, true, 7), (52, true, 7), (53, true, 7), (54, true, 7), (55, true, 7), (56, true, 107), (59, true, 50), (62, true, 7), (64, true, 50), (66, true, 20), (67, true, 90), (68, true, 40), (70, true, 40), (71, true, 10), (72, true, 90), (73, true, 20), (75, true, 40), (77, true, 7), (78, true, 7), (79, true, 7), (81, true, 107), (84, true, 7), (85, true, 7), (86, true, 7), (88, true, 107), (91, true, 7), (93, true, 107), (96, true, 24), (97, true, 83), (98, true, 69), (100, true, 38), (102, true, 207), (105, true, 20), (106, true, 30), (107, true, 40), (109, true, 20), (110, true, 90), (115, true, 7), (116, true, 43), (118, true, 632), (119, true, 90), (120, true, 90), (121, true, 90), (122, true, 83), (123, true, 90), (124, true, 90), (125, true, 677), (126, false, 587)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R253J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R253J101t2_sparse1)
    (cert := [(0, true, 9), (2, true, 9), (3, true, 9), (4, true, 9), (5, true, 9), (6, true, 18), (7, true, 16), (8, true, 9), (9, true, 18), (10, true, 9), (12, true, 18), (13, true, 18), (14, true, 9), (15, true, 2), (17, true, 18), (18, true, 18), (23, true, 10), (25, true, 4), (26, true, 6), (33, true, 2), (35, true, 18), (36, true, 2), (37, true, 8), (38, true, 8), (39, true, 2), (40, true, 10), (43, true, 18), (48, true, 18), (49, true, 18), (51, true, 106), (58, true, 20), (59, true, 10), (63, true, 4), (64, true, 6), (67, true, 18), (68, true, 12), (70, true, 10), (72, true, 4), (74, true, 8), (75, true, 18), (80, true, 2), (82, true, 18), (90, true, 20), (95, true, 20), (96, true, 18), (97, true, 2), (100, true, 20), (101, true, 14), (104, true, 26), (105, true, 10), (110, true, 18), (111, true, 12), (116, true, 10), (118, true, 18), (119, true, 18), (120, true, 18), (121, true, 2), (122, true, 18), (124, true, 18), (126, true, 36), (128, false, 106)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R253J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R253J101t2_sparse1)
    (cert := [(2, true, 12), (3, true, 14), (5, true, 2), (6, true, 14), (7, true, 14), (8, true, 2), (9, true, 14), (10, true, 12), (12, true, 14), (13, true, 14), (14, true, 2), (16, true, 14), (18, true, 14), (24, true, 12), (25, true, 8), (26, true, 4), (33, true, 14), (37, true, 12), (39, true, 12), (41, true, 12), (43, true, 14), (44, true, 14), (48, true, 84), (49, true, 14), (58, true, 14), (59, true, 2), (60, true, 10), (61, true, 70), (64, true, 12), (67, true, 2), (68, true, 2), (69, true, 22), (71, true, 12), (72, true, 6), (74, true, 14), (76, true, 6), (80, true, 14), (87, true, 14), (92, true, 14), (96, true, 14), (98, true, 14), (101, true, 28), (105, true, 2), (106, true, 10), (110, true, 4), (111, true, 22), (112, true, 10), (113, true, 10), (114, true, 5), (116, true, 2), (118, true, 14), (119, true, 14), (120, true, 14), (122, true, 14), (123, true, 12), (124, true, 28), (126, true, 98), (131, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

