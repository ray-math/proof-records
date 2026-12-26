import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T3R255J229T3Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t3_sparse1)
    (cert := [(0, true, 70), (2, true, 70), (4, true, 70), (5, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (15, true, 35), (16, true, 35), (17, true, 35), (20, true, 60), (23, true, 70), (24, true, 35), (25, true, 70), (26, true, 35), (27, true, 35), (28, true, 70), (30, true, 70), (34, true, 60), (35, true, 42), (36, true, 42), (37, true, 21), (38, true, 42), (39, true, 42), (40, true, 21), (41, true, 7), (42, true, 77), (43, true, 35), (44, true, 35), (45, true, 35), (47, true, 70), (51, true, 60), (54, true, 60), (56, true, 60), (60, true, 10), (61, true, 10), (62, true, 10), (64, true, 30), (65, true, 10), (68, true, 40), (69, true, 10), (70, true, 30), (72, true, 5), (73, true, 70), (75, true, 70), (77, true, 70), (79, true, 70), (80, true, 70), (81, true, 70), (83, true, 70), (84, true, 70), (86, true, 70), (90, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t3_sparse1)
    (cert := [(0, true, 70), (1, true, 70), (3, true, 70), (4, true, 70), (6, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (15, true, 35), (16, true, 35), (17, true, 35), (19, true, 10), (20, true, 20), (21, true, 10), (22, true, 20), (23, true, 70), (24, true, 35), (25, true, 70), (26, true, 35), (27, true, 35), (28, true, 70), (32, true, 70), (33, true, 60), (35, true, 42), (36, true, 42), (37, true, 21), (38, true, 42), (39, true, 42), (40, true, 21), (41, true, 7), (42, true, 77), (43, true, 35), (44, true, 35), (45, true, 35), (47, true, 70), (51, true, 60), (53, true, 10), (55, true, 50), (56, true, 60), (63, true, 10), (64, true, 50), (65, true, 60), (70, true, 30), (72, true, 5), (74, true, 70), (76, true, 70), (78, true, 70), (79, true, 70), (80, true, 70), (81, true, 70), (83, true, 70), (84, true, 70), (86, true, 70), (89, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t3_sparse1)
    (cert := [(0, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (15, true, 35), (16, true, 35), (17, true, 35), (18, true, 40), (22, true, 20), (23, true, 70), (24, true, 35), (25, true, 70), (26, true, 35), (27, true, 35), (28, true, 70), (31, true, 70), (34, true, 60), (35, true, 42), (36, true, 42), (37, true, 21), (38, true, 35), (39, true, 35), (40, true, 35), (42, true, 70), (43, true, 42), (44, true, 42), (45, true, 21), (46, true, 7), (47, true, 77), (48, true, 30), (49, true, 20), (50, true, 10), (55, true, 60), (57, true, 50), (59, true, 10), (62, true, 60), (66, true, 10), (68, true, 50), (70, true, 25), (71, true, 10), (73, true, 70), (77, true, 70), (78, true, 70), (79, true, 70), (80, true, 70), (81, true, 70), (83, true, 70), (84, true, 70), (86, true, 70), (88, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t3_sparse1)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 10), (23, true, 10), (24, true, 5), (25, true, 10), (26, true, 5), (27, true, 5), (28, true, 10), (29, true, 60), (33, true, 10), (35, true, 6), (36, true, 6), (37, true, 3), (38, true, 5), (39, true, 5), (40, true, 5), (42, true, 10), (43, true, 6), (44, true, 6), (45, true, 3), (46, true, 1), (47, true, 11), (52, true, 10), (54, true, 10), (58, true, 10), (63, true, 10), (67, true, 10), (70, true, 5), (73, true, 10), (77, true, 10), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (83, true, 10), (84, true, 10), (86, true, 10), (88, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

