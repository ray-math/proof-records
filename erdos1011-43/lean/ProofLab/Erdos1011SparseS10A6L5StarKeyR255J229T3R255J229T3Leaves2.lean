import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T3R255J229T3Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t3_sparse2)
    (cert := [(0, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (13, true, 35), (14, true, 35), (15, true, 35), (16, true, 40), (17, true, 20), (22, true, 70), (23, true, 35), (24, true, 70), (25, true, 35), (27, true, 35), (28, true, 70), (29, true, 70), (31, true, 60), (32, true, 42), (33, true, 42), (34, true, 21), (35, true, 35), (36, true, 35), (37, true, 35), (39, true, 70), (40, true, 42), (41, true, 42), (42, true, 21), (43, true, 7), (44, true, 77), (45, true, 30), (46, true, 20), (47, true, 10), (52, true, 60), (55, true, 50), (57, true, 10), (61, true, 60), (64, true, 10), (65, true, 50), (66, true, 25), (67, true, 10), (69, true, 70), (73, true, 70), (74, true, 70), (75, true, 70), (76, true, 70), (77, true, 70), (80, true, 70), (81, true, 70), (83, true, 70), (85, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t3_sparse2)
    (cert := [(0, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 10), (22, true, 10), (23, true, 5), (24, true, 10), (25, true, 5), (26, true, 10), (27, true, 5), (31, true, 10), (32, true, 6), (33, true, 6), (34, true, 3), (35, true, 6), (36, true, 6), (37, true, 3), (38, true, 1), (39, true, 11), (40, true, 5), (41, true, 5), (42, true, 5), (44, true, 10), (47, true, 5), (48, true, 5), (50, true, 10), (56, true, 10), (60, true, 10), (65, true, 10), (66, true, 5), (69, true, 10), (70, true, 10), (71, true, 10), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 10), (80, true, 10), (81, true, 10), (82, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t3_sparse2)
    (cert := [(0, true, 70), (1, true, 70), (4, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (13, true, 35), (14, true, 35), (15, true, 35), (16, true, 60), (18, true, 70), (19, true, 70), (20, true, 70), (21, true, 70), (23, true, 35), (25, true, 35), (27, true, 35), (30, true, 60), (32, true, 42), (33, true, 42), (34, true, 21), (35, true, 35), (36, true, 35), (37, true, 35), (39, true, 70), (40, true, 42), (41, true, 42), (42, true, 21), (43, true, 7), (44, true, 77), (48, true, 60), (49, true, 30), (51, true, 10), (53, true, 10), (54, true, 10), (57, true, 60), (58, true, 10), (59, true, 40), (62, true, 10), (63, true, 60), (66, true, 30), (68, true, 5), (70, true, 70), (71, true, 70), (72, true, 70), (75, true, 70), (76, true, 70), (77, true, 70), (79, true, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

