import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T4R255J229T4Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t4_sparse1)
    (cert := [(0, true, 110), (3, true, 110), (4, true, 110), (5, true, 110), (6, true, 110), (7, true, 110), (8, true, 110), (9, true, 110), (10, true, 110), (11, true, 105), (12, true, 105), (13, true, 5), (14, true, 110), (15, true, 10), (16, true, 55), (17, true, 55), (18, true, 55), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 90), (25, true, 30), (30, true, 590), (32, true, 55), (35, true, 55), (36, true, 55), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 120), (46, true, 66), (47, true, 66), (48, true, 33), (49, true, 66), (50, true, 66), (51, true, 33), (52, true, 11), (53, true, 121), (54, true, 55), (55, true, 55), (56, true, 55), (58, true, 110), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 10), (64, true, 120), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 120), (76, true, 10), (77, true, 10), (78, true, 120), (81, true, 5), (82, true, 5), (84, true, 120), (87, true, 20), (88, true, 100), (91, true, 10), (92, true, 45), (94, true, 110), (95, true, 100), (96, true, 110), (98, true, 110), (99, true, 110), (100, true, 110), (105, false, 590)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t4_sparse1)
    (cert := [(1, true, 10), (2, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (14, true, 10), (16, true, 5), (17, true, 5), (18, true, 5), (25, true, 10), (31, true, 10), (32, true, 5), (33, true, 40), (35, true, 5), (36, true, 5), (43, true, 10), (46, true, 6), (47, true, 6), (48, true, 3), (49, true, 5), (50, true, 5), (51, true, 5), (53, true, 10), (54, true, 6), (55, true, 6), (56, true, 3), (57, true, 1), (58, true, 11), (66, true, 10), (73, true, 10), (79, true, 10), (83, true, 10), (88, true, 10), (92, true, 5), (95, true, 10), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 10), (100, true, 10), (101, true, 10), (105, true, 10), (106, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t4_sparse1)
    (cert := [(1, true, 10), (2, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (12, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (24, true, 10), (31, true, 10), (32, true, 5), (34, true, 10), (35, true, 5), (36, true, 5), (44, true, 5), (45, true, 5), (46, true, 6), (47, true, 6), (48, true, 3), (49, true, 5), (50, true, 5), (51, true, 5), (53, true, 10), (54, true, 6), (55, true, 6), (56, true, 3), (57, true, 1), (58, true, 11), (65, true, 10), (75, true, 10), (80, true, 10), (85, true, 5), (86, true, 5), (89, true, 10), (92, true, 5), (95, true, 10), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 10), (100, true, 10), (101, true, 10), (105, true, 10), (106, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t4_sparse1)
    (cert := [(0, true, 70), (1, true, 70), (3, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (16, true, 35), (17, true, 35), (18, true, 35), (24, true, 60), (26, true, 70), (27, true, 70), (28, true, 70), (29, true, 70), (32, true, 35), (35, true, 35), (36, true, 35), (42, true, 50), (45, true, 10), (46, true, 42), (47, true, 42), (48, true, 21), (49, true, 35), (50, true, 35), (51, true, 35), (53, true, 70), (54, true, 42), (55, true, 42), (56, true, 21), (57, true, 7), (58, true, 77), (63, true, 10), (64, true, 20), (66, true, 10), (67, true, 10), (68, true, 10), (74, true, 60), (79, true, 60), (86, true, 60), (90, true, 60), (92, true, 25), (93, true, 10), (95, true, 70), (96, true, 70), (97, true, 70), (98, true, 70), (99, true, 70), (100, true, 70), (104, true, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

