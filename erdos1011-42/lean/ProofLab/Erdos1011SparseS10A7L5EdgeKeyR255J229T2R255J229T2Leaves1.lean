import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t2_sparse1)
    (cert := [(1, true, 2), (2, true, 20), (3, true, 20), (6, true, 20), (8, true, 20), (9, true, 20), (10, true, 20), (12, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 20), (21, true, 20), (22, true, 20), (23, true, 10), (24, true, 10), (25, true, 10), (27, true, 5), (28, true, 10), (30, true, 20), (31, true, 10), (33, true, 10), (36, true, 20), (37, true, 5), (39, true, 12), (40, true, 12), (41, true, 6), (42, true, 10), (43, true, 10), (44, true, 10), (46, true, 20), (49, true, 12), (50, true, 12), (51, true, 6), (52, true, 2), (57, true, 5), (59, true, 5), (62, true, 5), (64, true, 5), (66, true, 5), (68, true, 5), (69, true, 15), (70, true, 5), (75, true, 5), (76, true, 5), (78, true, 20), (79, true, 20), (80, true, 20), (81, true, 20), (82, true, 18), (85, false, 22), (86, true, 20), (87, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t2_sparse1)
    (cert := [(34, true, 1), (53, true, 1), (54, true, 1), (55, true, 1), (83, false, 1), (85, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t2_sparse1)
    (cert := [(0, true, 20), (4, true, 5), (5, true, 20), (6, true, 20), (7, true, 20), (9, true, 20), (11, true, 20), (12, true, 20), (13, true, 10), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 20), (21, true, 20), (22, true, 20), (23, true, 15), (24, true, 15), (25, true, 15), (26, true, 10), (27, true, 20), (28, true, 15), (29, true, 205), (31, true, 15), (33, true, 15), (34, true, 30), (35, true, 20), (38, true, 30), (39, true, 12), (40, true, 32), (41, true, 1), (42, true, 12), (43, true, 12), (44, true, 21), (45, true, 7), (46, true, 27), (47, true, 10), (49, true, 5), (50, true, 35), (51, true, 5), (53, true, 30), (58, true, 30), (61, true, 30), (63, true, 30), (64, true, 10), (65, true, 20), (67, true, 30), (71, true, 60), (72, true, 15), (73, true, 15), (74, true, 15), (77, true, 20), (78, true, 20), (79, true, 20), (80, true, 20), (82, true, 15), (83, false, 30), (84, true, 20), (85, false, 205)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t2_sparse1)
    (cert := [(3, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (9, true, 40), (11, true, 40), (12, true, 40), (13, true, 40), (14, true, 40), (15, true, 40), (16, true, 40), (17, true, 40), (18, true, 40), (19, true, 40), (20, true, 40), (21, true, 40), (22, true, 40), (23, true, 40), (24, true, 40), (25, true, 40), (27, true, 5), (28, true, 40), (30, true, 40), (31, true, 40), (32, true, 160), (35, true, 40), (37, true, 5), (39, true, 48), (40, true, 48), (41, true, 24), (42, true, 48), (43, true, 48), (44, true, 24), (45, true, 48), (46, true, 88), (48, true, 40), (50, true, 120), (55, true, 80), (56, true, 5), (60, true, 5), (62, true, 5), (64, true, 5), (66, true, 5), (68, true, 25), (69, true, 35), (70, true, 25), (75, true, 5), (76, true, 35), (77, true, 40), (78, true, 40), (79, true, 40), (80, true, 40), (82, true, 40), (84, true, 40), (85, true, 40), (86, false, 200)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

