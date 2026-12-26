import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T2R253J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t2_sparse0)
    (cert := [(3, true, 2), (4, true, 28), (5, true, 2), (7, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 4), (19, true, 4), (20, true, 2), (21, true, 6), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 4), (27, true, 2), (28, true, 50), (32, true, 4), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (39, true, 6), (43, true, 4), (44, true, 2), (45, true, 36), (46, true, 6), (47, true, 12), (52, true, 6), (55, true, 2), (56, true, 10), (58, true, 6), (63, true, 6), (68, true, 6), (72, true, 2), (73, true, 2), (74, true, 2), (77, true, 2), (78, true, 2), (80, true, 2), (81, true, 6), (82, true, 12), (86, true, 6), (87, true, 2), (88, true, 4), (89, true, 3), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (96, true, 2), (97, false, 36), (98, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t2_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (3, true, 3), (9, true, 38), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (18, true, 5), (19, true, 5), (20, true, 3), (21, true, 8), (22, true, 2), (23, true, 3), (25, true, 3), (26, true, 5), (27, true, 3), (29, true, 3), (30, true, 67), (32, true, 5), (33, true, 3), (34, true, 3), (35, true, 2), (36, true, 3), (40, true, 8), (43, true, 5), (44, true, 3), (45, true, 47), (46, true, 8), (47, true, 3), (50, true, 13), (52, true, 8), (53, true, 13), (55, true, 3), (59, true, 8), (65, true, 8), (67, true, 1), (69, true, 3), (70, true, 1), (71, true, 3), (72, true, 3), (73, true, 3), (75, true, 2), (77, true, 8), (81, true, 8), (82, true, 16), (86, true, 8), (87, true, 3), (88, true, 5), (89, true, 4), (91, true, 3), (92, true, 3), (93, true, 3), (94, true, 3), (96, true, 3), (97, false, 47), (98, true, 3), (99, false, 67)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t2_sparse0)
    (cert := [(0, true, 12), (1, true, 12), (3, true, 6), (6, true, 6), (10, true, 12), (11, true, 6), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 12), (17, true, 12), (18, true, 18), (19, true, 30), (21, true, 30), (22, true, 6), (24, true, 12), (25, true, 12), (26, true, 30), (29, true, 12), (31, true, 12), (32, true, 30), (34, true, 12), (35, true, 6), (36, true, 12), (37, true, 156), (41, true, 30), (43, true, 30), (45, true, 134), (46, true, 30), (47, true, 48), (48, true, 12), (52, true, 30), (53, true, 8), (54, true, 20), (55, true, 12), (56, true, 20), (61, true, 30), (62, true, 6), (64, true, 12), (66, true, 12), (70, true, 30), (73, true, 6), (75, true, 24), (78, true, 30), (81, true, 30), (83, true, 48), (84, true, 12), (85, true, 12), (86, true, 18), (87, true, 12), (88, true, 18), (89, true, 15), (91, true, 12), (92, true, 6), (93, true, 12), (94, true, 12), (95, true, 12), (96, true, 12), (97, false, 134), (98, true, 12), (99, true, 12), (100, false, 156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t2_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 1), (3, true, 6), (8, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (19, true, 6), (21, true, 6), (25, true, 5), (26, true, 6), (29, true, 6), (31, true, 6), (32, true, 6), (34, true, 6), (38, true, 6), (42, true, 5), (44, true, 6), (45, true, 12), (46, true, 6), (48, true, 6), (49, true, 6), (51, true, 6), (54, true, 6), (55, true, 6), (57, true, 4), (60, true, 1), (62, true, 2), (64, true, 2), (66, true, 1), (69, true, 5), (72, true, 5), (76, true, 4), (79, true, 1), (81, true, 6), (83, true, 6), (84, true, 6), (86, true, 6), (87, true, 6), (89, true, 2), (90, true, 1), (91, true, 5), (92, true, 6), (93, true, 6), (96, true, 6), (97, false, 12), (98, true, 6), (99, true, 6), (100, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

