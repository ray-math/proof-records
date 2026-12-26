import ProofLab.Erdos1011SparseS8L5KeyR125J101T4R125J101T4Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t4_sparse1)
    (cert := [(0, true, 6), (1, true, 8), (2, true, 4), (3, true, 2), (4, true, 8), (5, true, 8), (9, true, 8), (10, true, 2), (11, true, 8), (14, true, 4), (15, true, 42), (17, true, 8), (19, true, 8), (21, true, 8), (23, true, 10), (28, true, 10), (33, true, 10), (35, true, 6), (36, true, 4), (37, true, 6), (38, true, 4), (39, true, 20), (44, true, 8), (45, true, 2), (48, true, 2), (49, true, 8), (50, true, 8), (51, true, 2), (52, true, 2), (53, true, 8), (54, true, 5), (57, true, 8), (58, true, 8), (60, true, 8), (61, true, 8), (62, true, 8), (64, true, 8), (65, true, 4), (66, false, 42)])
    (bcert := [(110, false, 2), (118, false, 2), (236, false, 2), (238, false, 20), (244, false, 2), (246, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t4_sparse1)
    (cert := [(0, true, 100), (1, true, 78), (4, true, 78), (5, true, 78), (6, true, 2), (7, true, 20), (8, true, 22), (9, true, 78), (11, true, 26), (12, true, 10), (13, true, 12), (14, true, 78), (16, true, 78), (17, true, 78), (18, true, 22), (19, true, 78), (20, true, 22), (21, true, 100), (22, true, 22), (24, true, 26), (25, true, 22), (26, true, 22), (27, true, 22), (29, true, 26), (30, true, 22), (31, true, 22), (32, true, 22), (34, true, 26), (35, true, 26), (37, true, 26), (40, true, 26), (41, true, 26), (42, true, 52), (43, true, 22), (44, true, 34), (45, true, 14), (46, true, 18), (47, true, 30), (50, true, 26), (52, true, 26), (55, true, 26), (56, true, 13), (57, true, 100), (58, true, 100), (59, true, 74), (60, true, 100), (61, true, 100), (62, true, 78), (63, true, 22), (64, true, 78), (65, true, 78), (66, true, 78)])
    (bcert := [(238, false, 156), (246, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

