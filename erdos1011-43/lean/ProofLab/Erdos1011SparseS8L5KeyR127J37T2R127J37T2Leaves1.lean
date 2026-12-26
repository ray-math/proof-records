import ProofLab.Erdos1011SparseS8L5KeyR127J37T2R127J37T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse1)
    (cert := [(0, true, 49), (1, true, 28), (3, true, 49), (4, true, 73), (5, true, 21), (6, true, 49), (7, true, 4), (8, true, 49), (9, true, 5), (10, true, 21), (13, true, 24), (16, true, 49), (17, true, 73), (18, true, 49), (19, true, 49), (26, true, 33), (27, true, 21), (28, true, 33), (29, true, 12), (31, true, 33), (32, true, 12), (36, true, 21), (38, true, 21), (40, true, 7), (41, true, 24), (42, true, 44), (45, true, 33), (46, true, 12), (47, true, 12), (50, true, 12), (54, true, 12), (55, true, 4), (56, true, 4), (57, true, 4), (60, true, 49), (61, true, 5), (65, true, 6), (66, true, 21), (68, true, 28), (69, true, 49), (72, false, 24), (74, true, 98), (75, true, 122)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse1)
    (cert := [(9, true, 2), (20, true, 2), (24, true, 5), (27, true, 1), (36, true, 1), (40, true, 3), (60, true, 2), (66, true, 1), (73, false, 2), (74, false, 5)])
    (bcert := [(137, false, 1), (230, false, 1), (236, false, 1), (244, false, 1), (264, false, 1), (292, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse1)
    (cert := [(9, true, 2), (20, true, 2), (34, true, 5), (37, true, 1), (39, true, 1), (42, true, 3), (60, true, 2), (66, true, 1), (73, false, 2), (77, false, 5)])
    (bcert := [(137, false, 1), (230, false, 1), (233, false, 1), (236, false, 1), (244, false, 1), (292, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse1)
    (cert := [(0, true, 10), (2, true, 5), (4, true, 15), (6, true, 5), (8, true, 5), (9, true, 1), (11, true, 5), (12, true, 5), (14, true, 15), (15, true, 15), (18, true, 5), (19, true, 5), (20, true, 56), (21, true, 10), (22, true, 10), (23, true, 10), (25, true, 6), (26, true, 6), (28, true, 6), (29, true, 6), (30, true, 54), (32, true, 7), (33, true, 9), (35, true, 6), (41, true, 6), (43, true, 10), (44, true, 9), (45, true, 6), (46, true, 6), (48, true, 6), (49, true, 2), (51, true, 2), (52, true, 2), (53, true, 7), (56, true, 7), (58, true, 10), (59, true, 5), (60, true, 1), (62, true, 10), (63, true, 10), (64, true, 10), (65, true, 3), (67, true, 15), (68, true, 15), (69, true, 5), (70, true, 1), (71, true, 9), (72, true, 30), (73, false, 56), (74, true, 6), (76, false, 9), (77, true, 6), (78, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

