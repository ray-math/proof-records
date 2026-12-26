import ProofLab.Erdos1011SparseS10A7L5EdgeRemainingB1R255J229T3Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t3_sparse1)
    (cert := [(0, true, 15), (1, true, 20), (2, true, 5), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 5), (7, true, 20), (8, true, 20), (9, true, 10), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 15), (20, true, 15), (21, true, 15), (22, true, 10), (23, true, 20), (24, true, 15), (25, true, 190), (27, true, 15), (28, true, 15), (29, true, 15), (32, true, 30), (33, true, 19), (34, true, 26), (36, true, 26), (37, true, 19), (39, true, 21), (40, true, 41), (41, true, 7), (42, true, 3), (43, true, 5), (44, true, 2), (45, true, 38), (46, true, 20), (47, true, 7), (48, true, 3), (50, true, 30), (52, true, 30), (54, true, 30), (55, true, 10), (56, true, 20), (58, true, 30), (62, true, 60), (63, true, 15), (64, true, 15), (66, true, 15), (69, true, 20), (70, true, 20), (71, true, 20), (72, true, 20), (74, true, 15), (76, false, 190)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t3_sparse1)
    (cert := [(1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 5), (24, true, 10), (26, true, 20), (27, true, 10), (28, true, 10), (31, true, 5), (33, true, 12), (34, true, 12), (35, true, 6), (36, true, 12), (37, true, 12), (38, true, 6), (39, true, 2), (40, true, 22), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 20), (49, true, 5), (51, true, 5), (53, true, 5), (55, true, 5), (57, true, 5), (59, true, 5), (60, true, 15), (61, true, 5), (67, true, 5), (68, true, 5), (69, true, 20), (70, true, 20), (71, true, 20), (72, true, 20), (76, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t3_sparse1)
    (cert := [(0, true, 15), (1, true, 20), (2, true, 5), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 5), (8, true, 20), (9, true, 10), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 15), (20, true, 15), (21, true, 15), (22, true, 10), (23, true, 20), (24, true, 15), (25, true, 190), (27, true, 15), (28, true, 15), (30, true, 15), (32, true, 30), (33, true, 19), (34, true, 26), (36, true, 26), (37, true, 19), (39, true, 21), (40, true, 41), (41, true, 7), (42, true, 3), (43, true, 5), (44, true, 2), (45, true, 38), (46, true, 20), (47, true, 7), (48, true, 3), (50, true, 30), (52, true, 30), (54, true, 30), (55, true, 10), (56, true, 20), (58, true, 30), (62, true, 60), (63, true, 15), (65, true, 15), (66, true, 15), (69, true, 20), (70, true, 20), (71, true, 20), (72, true, 20), (75, true, 15), (76, false, 190)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 3 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t3_sparse1)
    (cert := [(1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 5), (24, true, 10), (26, true, 20), (27, true, 10), (28, true, 10), (31, true, 5), (33, true, 12), (34, true, 12), (35, true, 6), (36, true, 12), (37, true, 12), (38, true, 6), (39, true, 2), (40, true, 22), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 20), (49, true, 5), (51, true, 5), (53, true, 5), (55, true, 5), (57, true, 5), (59, true, 5), (60, true, 15), (61, true, 5), (67, true, 5), (68, true, 5), (69, true, 20), (70, true, 20), (71, true, 20), (72, true, 20), (76, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R255J229t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

