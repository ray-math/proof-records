import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t2_sparse2)
    (cert := [(0, true, 4), (1, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (15, true, 4), (16, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 2), (28, true, 2), (29, true, 2), (31, true, 1), (32, true, 2), (34, true, 4), (37, true, 2), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 1), (44, true, 6), (46, true, 2), (47, true, 2), (48, true, 2), (51, true, 2), (54, true, 2), (55, true, 2), (56, true, 4), (59, true, 4), (63, true, 1), (67, true, 1), (69, true, 1), (72, true, 1), (74, true, 1), (76, true, 1), (77, true, 3), (78, true, 1), (83, true, 1), (84, true, 1), (85, true, 4), (86, true, 4), (87, true, 4), (88, true, 4), (91, true, 4), (92, false, 4), (93, true, 4), (94, true, 4), (95, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t2_sparse2)
    (cert := [(0, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (7, true, 5), (8, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 5), (32, true, 5), (36, true, 30), (38, true, 5), (43, true, 6), (44, true, 6), (45, true, 3), (47, true, 15), (53, true, 10), (55, true, 6), (56, true, 1), (57, true, 8), (58, true, 6), (59, true, 11), (62, true, 5), (76, true, 5), (78, true, 5), (84, true, 5), (88, true, 5), (89, true, 5), (90, true, 5), (91, true, 5), (93, false, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t2_sparse2)
    (cert := [(0, true, 40), (2, true, 40), (6, true, 10), (9, true, 40), (10, true, 40), (12, true, 40), (14, true, 40), (15, true, 40), (16, true, 40), (17, true, 20), (18, true, 40), (19, true, 40), (20, true, 40), (21, true, 40), (22, true, 40), (23, true, 40), (24, true, 40), (25, true, 40), (26, true, 40), (27, true, 30), (28, true, 30), (29, true, 30), (30, true, 20), (31, true, 40), (32, true, 30), (33, true, 410), (37, true, 30), (38, true, 30), (42, true, 60), (43, true, 52), (44, true, 29), (45, true, 9), (46, true, 45), (47, true, 45), (49, true, 35), (50, true, 75), (52, true, 20), (56, true, 17), (57, true, 73), (58, true, 7), (59, true, 47), (60, true, 3), (61, true, 17), (65, true, 60), (68, true, 60), (71, true, 60), (72, true, 20), (73, true, 40), (75, true, 60), (79, true, 120), (80, true, 30), (81, true, 30), (82, true, 30), (86, true, 40), (87, true, 40), (88, true, 40), (91, true, 30), (94, false, 410)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t2_sparse2)
    (cert := [(0, true, 65), (2, true, 10), (3, true, 10), (5, true, 5), (10, true, 10), (12, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 10), (32, true, 5), (34, true, 65), (35, true, 60), (37, true, 5), (38, true, 5), (41, true, 10), (43, true, 6), (44, true, 6), (45, true, 3), (46, true, 6), (47, true, 6), (48, true, 3), (49, true, 1), (50, true, 11), (55, true, 5), (56, true, 5), (57, true, 5), (59, true, 10), (64, true, 10), (66, true, 10), (70, true, 10), (73, true, 10), (74, true, 10), (77, true, 20), (80, true, 5), (81, true, 5), (82, true, 5), (87, true, 10), (88, true, 10), (89, true, 10), (91, true, 10), (94, true, 65), (96, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

