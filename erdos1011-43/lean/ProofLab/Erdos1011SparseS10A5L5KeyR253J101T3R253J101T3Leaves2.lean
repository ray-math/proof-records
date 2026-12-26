import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t3_sparse2)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 1), (18, true, 1), (19, true, 2), (20, true, 1), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 1), (51, true, 1), (54, true, 2), (57, true, 1), (59, true, 1), (60, true, 2), (61, true, 1), (63, true, 1), (65, true, 2), (68, true, 1), (69, true, 2), (73, true, 2), (74, true, 2), (77, true, 2), (82, true, 2), (83, true, 1), (86, true, 2), (89, true, 1), (90, true, 1), (91, true, 2), (92, true, 2), (93, true, 2), (95, true, 2), (97, false, 2), (102, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R253J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t3_sparse2)
    (cert := [(2, true, 2), (3, true, 2), (6, true, 2), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 2), (13, true, 2), (14, true, 1), (16, true, 1), (18, true, 1), (19, true, 2), (20, true, 1), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (47, true, 2), (48, true, 1), (51, true, 1), (52, true, 2), (56, true, 1), (59, true, 1), (60, true, 1), (61, true, 2), (64, true, 1), (65, true, 2), (67, true, 1), (69, true, 2), (72, true, 2), (76, true, 2), (79, true, 2), (81, true, 2), (84, true, 1), (85, true, 1), (88, true, 2), (90, true, 1), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 2), (97, false, 2), (101, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R253J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t3_sparse2)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (7, true, 2), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 2), (13, true, 2), (14, true, 1), (15, true, 1), (17, true, 1), (19, true, 2), (20, true, 1), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (49, true, 1), (50, true, 1), (55, true, 2), (57, true, 1), (59, true, 1), (60, true, 2), (61, true, 1), (64, true, 1), (67, true, 2), (68, true, 1), (70, true, 2), (73, true, 2), (74, true, 2), (77, true, 2), (80, true, 2), (84, true, 1), (86, true, 2), (88, true, 1), (90, true, 1), (91, true, 2), (92, true, 2), (93, true, 2), (95, true, 2), (96, true, 2), (100, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R253J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t3_sparse2)
    (cert := [(0, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (12, true, 2), (13, true, 2), (16, true, 1), (17, true, 1), (19, true, 2), (21, true, 1), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (49, true, 1), (50, true, 1), (53, true, 2), (57, true, 1), (58, true, 1), (60, true, 1), (62, true, 2), (64, true, 1), (66, true, 2), (68, true, 1), (70, true, 2), (71, true, 2), (75, true, 2), (78, true, 2), (82, true, 2), (83, true, 1), (85, true, 2), (87, true, 1), (90, true, 1), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 2), (99, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R253J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

