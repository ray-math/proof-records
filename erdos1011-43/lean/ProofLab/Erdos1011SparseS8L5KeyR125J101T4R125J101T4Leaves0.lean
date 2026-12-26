import ProofLab.Erdos1011SparseS8L5KeyR125J101T4R125J101T4Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t4_sparse0)
    (cert := [(0, true, 6), (4, true, 26), (5, true, 6), (6, true, 6), (7, true, 4), (9, true, 6), (12, true, 20), (15, true, 6), (16, true, 4), (20, true, 48), (22, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (30, true, 10), (36, true, 10), (41, true, 10), (43, true, 6), (44, true, 4), (45, true, 6), (47, true, 4), (48, true, 20), (53, true, 6), (54, true, 4), (55, true, 6), (58, true, 2), (59, true, 2), (62, true, 10), (64, true, 10), (65, true, 5), (69, true, 6), (70, true, 2), (71, true, 26), (72, true, 6), (73, true, 6), (75, false, 20), (76, false, 48)])
    (bcert := [(110, false, 10), (118, false, 4), (236, false, 4), (238, false, 8), (244, false, 4), (246, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t4_sparse0)
    (cert := [(0, true, 4), (1, true, 6), (2, true, 6), (3, true, 2), (4, true, 14), (5, true, 10), (6, true, 10), (9, true, 10), (12, true, 4), (15, true, 4), (21, true, 10), (22, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (31, true, 4), (37, true, 4), (42, true, 4), (43, true, 4), (46, true, 4), (49, true, 6), (50, true, 2), (51, true, 6), (53, true, 4), (55, true, 4), (60, true, 4), (64, true, 4), (65, true, 2), (67, true, 3), (68, true, 6), (69, true, 4), (70, true, 8), (71, true, 14), (72, true, 10), (73, true, 10), (75, false, 4), (76, true, 10)])
    (bcert := [(110, false, 10), (246, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t4_sparse0)
    (cert := [(4, true, 1), (5, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (13, true, 5), (14, true, 1), (16, true, 1), (19, true, 4), (20, true, 10), (22, true, 1), (26, true, 1), (28, true, 1), (30, true, 2), (36, true, 2), (41, true, 2), (43, true, 1), (44, true, 1), (45, true, 1), (47, true, 1), (48, true, 4), (53, true, 1), (54, true, 1), (55, true, 1), (57, true, 1), (61, true, 2), (63, true, 2), (65, true, 1), (68, true, 1), (69, true, 1), (71, true, 1), (72, true, 5), (73, true, 1), (75, true, 5), (76, false, 4), (77, false, 10)])
    (bcert := [(110, false, 1), (118, false, 1), (236, false, 1), (238, false, 4), (244, false, 1), (246, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t4_sparse0)
    (cert := [(0, true, 17), (4, true, 14), (5, true, 14), (8, true, 14), (9, true, 14), (10, true, 3), (11, true, 3), (13, true, 19), (16, true, 5), (17, true, 1), (18, true, 2), (19, true, 5), (21, true, 14), (22, true, 14), (23, true, 3), (26, true, 14), (27, true, 3), (28, true, 17), (29, true, 3), (32, true, 5), (33, true, 3), (34, true, 3), (35, true, 3), (37, true, 5), (38, true, 3), (39, true, 3), (40, true, 3), (42, true, 5), (43, true, 5), (45, true, 5), (49, true, 9), (50, true, 1), (51, true, 9), (52, true, 3), (53, true, 8), (55, true, 2), (56, true, 6), (60, true, 5), (63, true, 5), (66, true, 5), (67, true, 2), (68, true, 17), (69, true, 17), (70, true, 12), (71, true, 17), (72, true, 22), (73, true, 14), (74, true, 3), (75, true, 19), (76, false, 5), (77, true, 14)])
    (bcert := [(238, false, 28), (246, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

