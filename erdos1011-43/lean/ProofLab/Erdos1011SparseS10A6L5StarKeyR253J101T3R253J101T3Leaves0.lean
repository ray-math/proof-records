import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T3R253J101T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R253J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 3 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 3 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R253J101t3_sparse0)
    (cert := [(4, true, 21), (5, true, 21), (6, true, 21), (7, true, 9), (8, true, 21), (11, true, 21), (12, true, 21), (14, true, 21), (15, true, 21), (16, true, 18), (17, true, 3), (19, true, 42), (20, true, 21), (21, true, 21), (25, true, 12), (26, true, 28), (27, true, 14), (29, true, 42), (30, true, 168), (33, true, 42), (39, true, 12), (42, true, 21), (43, true, 21), (45, true, 42), (46, true, 7), (48, true, 28), (49, true, 49), (53, true, 42), (58, true, 84), (60, true, 9), (61, true, 3), (64, true, 12), (67, true, 9), (68, true, 3), (70, true, 12), (72, true, 12), (75, true, 21), (77, true, 9), (79, true, 15), (80, true, 9), (81, true, 35), (82, true, 7), (84, true, 49), (87, true, 35), (89, true, 28), (90, true, 49), (91, true, 7), (92, true, 14), (93, true, 21), (94, true, 21), (95, true, 6), (96, true, 15), (99, true, 21), (100, true, 21), (102, true, 12), (103, true, 21), (106, false, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R253J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 3 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 3 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R253J101t3_sparse0)
    (cert := [(4, true, 8), (5, true, 8), (8, true, 96), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 8), (18, true, 4), (19, true, 5), (20, true, 5), (22, true, 4), (23, true, 8), (25, true, 4), (26, true, 2), (27, true, 3), (29, true, 5), (31, true, 76), (33, true, 5), (34, true, 88), (40, true, 16), (42, true, 5), (45, true, 5), (46, true, 3), (48, true, 4), (49, true, 8), (50, true, 3), (51, true, 3), (52, true, 5), (55, true, 3), (57, true, 3), (58, true, 15), (60, true, 16), (65, true, 16), (66, true, 4), (67, true, 8), (68, true, 4), (69, true, 8), (70, true, 8), (72, true, 16), (78, true, 32), (81, true, 5), (83, true, 1), (84, true, 8), (85, true, 4), (87, true, 8), (97, true, 5), (98, true, 3), (99, true, 8), (100, true, 8), (101, true, 8), (102, true, 8), (103, true, 8), (105, false, 88), (106, true, 76)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R253J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 3 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 3 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R253J101t3_sparse0)
    (cert := [(0, true, 12), (2, true, 12), (5, true, 12), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 12), (12, true, 12), (13, true, 6), (14, true, 12), (15, true, 12), (17, true, 12), (18, true, 12), (19, true, 5), (20, true, 5), (22, true, 12), (24, true, 12), (27, true, 5), (29, true, 5), (32, true, 5), (35, true, 12), (36, true, 156), (41, true, 24), (43, true, 5), (45, true, 5), (46, true, 7), (49, true, 12), (50, true, 7), (51, true, 3), (52, true, 2), (54, true, 3), (55, true, 7), (57, true, 10), (58, true, 12), (62, true, 24), (63, true, 12), (64, true, 12), (68, true, 24), (69, true, 12), (70, true, 12), (73, true, 24), (79, true, 48), (81, true, 5), (84, true, 12), (85, true, 2), (86, true, 2), (87, true, 12), (88, true, 1), (97, true, 5), (98, true, 7), (99, true, 12), (100, true, 12), (101, true, 12), (102, true, 12), (103, true, 12), (105, true, 12), (106, false, 156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R253J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 3 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 3 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R253J101t3_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 4), (3, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 4), (12, true, 4), (13, true, 2), (14, true, 2), (15, true, 4), (16, true, 4), (19, true, 2), (21, true, 2), (22, true, 4), (23, true, 2), (27, true, 2), (28, true, 2), (33, true, 2), (35, true, 4), (37, true, 36), (38, true, 32), (39, true, 6), (43, true, 2), (44, true, 2), (47, true, 2), (49, true, 2), (50, true, 4), (53, true, 2), (55, true, 4), (56, true, 2), (57, true, 2), (59, true, 6), (63, true, 6), (67, true, 6), (69, true, 4), (70, true, 2), (71, true, 2), (74, true, 4), (76, true, 12), (81, true, 2), (87, true, 4), (88, true, 4), (97, true, 2), (98, true, 1), (99, true, 36), (100, true, 4), (101, true, 4), (102, true, 2), (103, true, 4), (104, true, 4), (105, true, 4), (106, true, 36), (108, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

