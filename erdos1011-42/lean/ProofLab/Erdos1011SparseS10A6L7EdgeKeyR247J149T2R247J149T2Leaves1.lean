import ProofLab.Erdos1011SparseS10A6L7EdgeKeyR247J149T2R247J149T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t2_sparse1)
    (cert := [(0, true, 2), (6, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (24, true, 2), (25, true, 10), (38, true, 1), (42, true, 1), (45, true, 1), (49, true, 2), (58, true, 10), (59, true, 2), (62, true, 1), (68, true, 1), (74, true, 1), (79, true, 2), (84, true, 8), (88, true, 1), (94, true, 2), (95, true, 1), (99, true, 2), (103, true, 1), (107, true, 1), (110, true, 2), (113, true, 1), (114, true, 2), (117, true, 1), (121, true, 2), (122, true, 2), (125, true, 2), (131, true, 2), (133, true, 4), (141, true, 1), (144, true, 2), (145, true, 2), (154, true, 10), (155, true, 2), (157, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t2_sparse1)
    (cert := [(0, true, 2), (3, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (24, true, 2), (25, true, 12), (37, true, 1), (42, true, 1), (44, true, 1), (50, true, 2), (59, true, 12), (62, true, 1), (69, true, 1), (74, true, 1), (79, true, 2), (85, true, 2), (86, true, 2), (87, true, 1), (89, true, 10), (95, true, 2), (96, true, 1), (101, true, 2), (103, true, 1), (107, true, 1), (108, true, 1), (110, true, 1), (113, true, 1), (114, true, 1), (117, true, 2), (121, true, 2), (122, true, 2), (127, true, 2), (129, true, 2), (135, true, 4), (141, true, 1), (146, true, 2), (148, true, 2), (155, true, 12), (157, true, 4), (158, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t2_sparse1)
    (cert := [(0, true, 636), (2, true, 330), (4, true, 294), (7, true, 970), (10, true, 310), (13, true, 640), (15, true, 620), (16, true, 1510), (17, true, 1240), (18, true, 970), (19, true, 890), (20, true, 1510), (21, true, 930), (23, true, 1550), (24, true, 970), (25, true, 970), (26, true, 40), (27, true, 40), (28, true, 40), (29, true, 10), (30, true, 30), (31, true, 40), (32, true, 40), (33, true, 40), (34, true, 40), (35, true, 40), (37, true, 465), (39, true, 40), (40, true, 40), (41, true, 40), (42, true, 465), (43, true, 40), (44, true, 465), (46, true, 40), (47, true, 40), (48, true, 40), (51, true, 116), (52, true, 40), (53, true, 40), (54, true, 40), (55, true, 40), (56, true, 580), (60, true, 40), (62, true, 465), (63, true, 814), (64, true, 40), (65, true, 40), (66, true, 310), (67, true, 40), (69, true, 465), (70, true, 40), (71, true, 970), (73, true, 465), (75, true, 40), (76, true, 40), (77, true, 40), (79, true, 116), (80, true, 40), (81, true, 40), (82, true, 40), (83, true, 40), (85, true, 930), (86, true, 814), (87, true, 465), (90, true, 1550), (91, true, 1280), (92, true, 40), (95, true, 930), (96, true, 465), (98, true, 40), (102, true, 116), (103, true, 465), (104, true, 40), (105, true, 40), (107, true, 155), (108, true, 465), (110, true, 775), (111, true, 40), (112, true, 465), (115, true, 310), (117, true, 1085), (119, true, 40), (120, true, 116), (122, true, 156), (127, true, 116), (128, true, 40), (131, true, 116), (136, true, 1046), (137, true, 40), (138, true, 40), (139, true, 40), (140, true, 40), (141, true, 58), (142, true, 407), (144, true, 970), (145, true, 930), (146, true, 1550), (147, true, 620), (148, true, 930), (149, true, 40), (150, false, 580), (151, false, 310), (152, true, 970), (156, true, 814), (157, true, 1744), (158, true, 2830)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t2_sparse1)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (11, true, 8), (16, true, 8), (17, true, 8), (20, true, 8), (21, true, 8), (22, true, 12), (23, true, 8), (24, true, 8), (36, true, 3), (42, true, 3), (45, true, 3), (49, true, 8), (50, true, 4), (51, true, 8), (57, true, 116), (61, true, 3), (69, true, 3), (72, true, 8), (74, true, 3), (78, true, 20), (88, true, 3), (93, true, 5), (94, true, 8), (95, true, 2), (97, true, 8), (100, true, 20), (103, true, 3), (106, true, 8), (107, true, 8), (109, true, 2), (110, true, 5), (112, true, 3), (114, true, 8), (116, true, 8), (117, true, 2), (118, true, 5), (120, true, 20), (122, true, 8), (123, true, 4), (124, true, 8), (126, true, 20), (129, true, 4), (130, true, 8), (132, true, 8), (134, true, 40), (141, true, 3), (143, true, 7), (145, true, 8), (147, true, 8), (148, true, 8), (153, true, 8), (154, false, 116)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

