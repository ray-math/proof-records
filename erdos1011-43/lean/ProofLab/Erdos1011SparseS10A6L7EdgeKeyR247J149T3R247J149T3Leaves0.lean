import ProofLab.Erdos1011SparseS10A6L7EdgeKeyR247J149T3R247J149T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t3_sparse0)
    (cert := [(0, true, 36), (1, true, 36), (5, true, 36), (6, true, 36), (8, true, 36), (9, true, 36), (10, true, 36), (12, true, 36), (16, true, 36), (17, true, 36), (18, true, 54), (19, true, 36), (20, true, 36), (21, true, 30), (24, true, 8), (26, true, 8), (29, true, 8), (31, true, 36), (32, true, 36), (33, true, 18), (34, true, 522), (38, true, 8), (42, true, 8), (44, true, 8), (46, true, 90), (50, true, 2), (51, true, 6), (53, true, 36), (54, true, 26), (55, true, 36), (57, true, 90), (61, true, 8), (62, true, 36), (63, true, 6), (65, true, 36), (66, true, 20), (71, true, 8), (73, true, 28), (74, true, 6), (76, true, 28), (77, true, 36), (81, true, 90), (84, true, 36), (85, true, 18), (86, true, 36), (88, true, 90), (92, true, 36), (93, true, 18), (94, true, 36), (96, true, 180), (103, true, 8), (104, true, 37), (106, true, 36), (108, true, 36), (111, false, 522)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t3_sparse0)
    (cert := [(0, true, 18), (2, true, 42), (3, true, 24), (5, true, 42), (7, true, 42), (13, true, 42), (14, true, 42), (16, true, 42), (17, true, 42), (18, true, 42), (19, true, 42), (20, true, 42), (23, true, 84), (25, true, 84), (28, true, 42), (30, true, 42), (32, true, 18), (35, true, 42), (38, true, 84), (40, true, 14), (41, true, 28), (42, true, 42), (43, true, 336), (45, true, 84), (48, true, 18), (49, true, 14), (51, true, 70), (52, true, 98), (54, true, 14), (55, true, 56), (59, true, 18), (60, true, 28), (61, true, 56), (63, true, 98), (65, true, 70), (67, true, 56), (68, true, 98), (69, true, 14), (70, true, 28), (72, true, 84), (77, true, 168), (78, true, 42), (79, true, 42), (80, true, 18), (84, true, 18), (89, true, 18), (91, true, 12), (94, true, 6), (95, true, 24), (97, true, 12), (98, true, 42), (99, true, 24), (101, true, 9), (102, true, 33), (105, true, 42), (108, true, 42), (111, true, 42), (113, false, 336)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t3_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (5, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (22, true, 1), (27, true, 1), (30, true, 1), (32, true, 2), (33, true, 2), (35, true, 2), (36, true, 22), (38, true, 1), (42, true, 1), (45, true, 1), (47, true, 4), (50, true, 1), (52, true, 1), (53, true, 2), (56, true, 2), (58, true, 4), (60, true, 1), (62, true, 2), (63, true, 2), (66, true, 1), (71, true, 1), (73, true, 2), (75, true, 2), (77, true, 1), (83, true, 4), (84, true, 2), (86, true, 2), (87, true, 2), (90, true, 2), (92, true, 4), (98, true, 8), (103, true, 1), (104, true, 1), (106, true, 2), (108, true, 2), (111, true, 2), (114, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t3_sparse0)
    (cert := [(0, true, 28), (2, true, 28), (4, true, 28), (6, true, 6), (7, true, 28), (8, true, 28), (9, true, 28), (13, true, 14), (15, true, 12), (16, true, 28), (17, true, 28), (18, true, 14), (19, true, 28), (20, true, 28), (23, true, 16), (26, true, 6), (27, true, 10), (30, true, 16), (32, true, 14), (33, true, 28), (35, true, 28), (37, true, 28), (38, true, 16), (39, true, 224), (40, true, 16), (45, true, 16), (48, true, 42), (49, true, 12), (50, true, 4), (52, true, 22), (54, true, 8), (56, true, 28), (59, true, 42), (61, true, 16), (64, true, 28), (65, true, 18), (66, true, 12), (71, true, 4), (72, true, 12), (73, true, 28), (74, true, 22), (76, true, 8), (80, true, 28), (82, true, 14), (84, true, 28), (86, true, 14), (90, true, 42), (94, true, 42), (100, true, 84), (103, true, 16), (104, true, 5), (107, true, 14), (108, true, 28), (109, true, 28), (111, true, 28), (114, true, 28), (115, false, 224)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

