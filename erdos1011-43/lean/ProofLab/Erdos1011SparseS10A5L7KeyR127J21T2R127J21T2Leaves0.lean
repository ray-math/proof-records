import ProofLab.Erdos1011SparseS10A5L7KeyR127J21T2R127J21T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R127J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R127J21t2_sparse0)
    (cert := [(0, true, 12), (1, true, 12), (3, true, 12), (4, true, 10), (6, true, 1), (7, true, 1), (8, true, 12), (9, true, 2), (10, true, 12), (11, true, 12), (12, true, 1), (14, true, 12), (15, true, 1), (16, true, 36), (20, true, 12), (21, true, 12), (22, true, 12), (23, true, 12), (34, true, 180), (41, true, 48), (53, true, 48), (60, true, 13), (61, true, 13), (62, true, 13), (63, true, 5), (64, true, 4), (65, true, 48), (68, true, 13), (69, true, 13), (70, true, 13), (71, true, 9), (74, true, 48), (76, true, 12), (77, true, 12), (78, true, 12), (79, true, 12), (80, true, 13), (81, true, 13), (82, true, 13), (83, true, 8), (85, true, 1), (86, true, 12), (87, true, 12), (88, true, 12), (91, true, 12), (94, true, 24), (96, true, 12), (98, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R127J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R127J21t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R127J21t2_sparse0)
    (cert := [(0, true, 48), (1, true, 48), (3, true, 48), (4, true, 48), (8, true, 48), (10, true, 48), (11, true, 48), (14, true, 48), (16, true, 16), (17, true, 29), (19, true, 29), (21, true, 32), (23, true, 32), (25, true, 29), (26, true, 29), (35, true, 48), (37, true, 29), (38, true, 29), (40, true, 32), (42, true, 16), (44, true, 16), (45, true, 29), (46, true, 29), (49, true, 29), (50, true, 19), (51, true, 10), (52, true, 16), (55, true, 48), (57, true, 29), (58, true, 29), (60, true, 19), (61, true, 48), (62, true, 19), (64, true, 7), (66, true, 16), (67, true, 48), (68, true, 19), (70, true, 38), (71, true, 36), (72, true, 16), (75, true, 48), (76, true, 16), (77, true, 48), (80, true, 19), (81, true, 19), (82, true, 19), (83, true, 31), (84, true, 5), (86, true, 19), (87, true, 19), (88, true, 19), (89, true, 17), (91, true, 19), (92, true, 29), (94, true, 3), (96, true, 48), (98, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R127J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R127J21t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R127J21t2_sparse0)
    (cert := [(0, true, 138), (1, true, 138), (2, true, 138), (4, true, 138), (5, true, 138), (10, true, 138), (13, true, 138), (16, true, 6), (18, true, 72), (19, true, 72), (21, true, 115), (24, true, 6), (25, true, 66), (26, true, 72), (27, true, 138), (28, true, 138), (29, true, 138), (30, true, 138), (31, true, 66), (32, true, 138), (33, true, 138), (36, true, 72), (38, true, 54), (39, true, 18), (40, true, 69), (41, true, 23), (43, true, 23), (45, true, 72), (47, true, 72), (48, true, 54), (49, true, 18), (51, true, 72), (54, true, 115), (56, true, 72), (59, true, 72), (60, true, 66), (61, true, 12), (62, true, 138), (65, true, 115), (68, true, 84), (69, true, 66), (70, true, 66), (72, true, 69), (73, true, 23), (75, true, 23), (79, true, 115), (80, true, 60), (82, true, 138), (84, true, 18), (88, true, 138), (90, true, 30), (91, true, 48), (92, true, 43), (93, true, 29), (95, true, 138), (96, true, 138), (97, true, 894)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R127J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

