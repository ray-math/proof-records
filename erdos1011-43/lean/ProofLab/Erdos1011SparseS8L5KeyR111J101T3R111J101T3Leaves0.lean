import ProofLab.Erdos1011SparseS8L5KeyR111J101T3R111J101T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J101t3_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 2), (4, true, 2), (5, true, 16), (6, true, 4), (7, true, 4), (8, true, 4), (14, true, 12), (17, true, 2), (21, true, 2), (24, true, 4), (26, true, 4), (29, true, 4), (34, true, 4), (36, true, 2), (44, true, 2), (48, true, 2), (54, true, 2), (56, true, 2), (57, true, 2), (59, true, 2), (60, true, 2), (62, true, 2), (64, true, 2), (69, true, 2), (72, true, 2), (74, true, 6), (77, true, 1), (78, true, 1), (80, true, 4), (81, true, 4), (82, true, 12), (83, true, 4), (84, true, 2), (87, false, 12)])
    (bcert := [(246, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J101t3_sparse0)
    (cert := [(0, true, 262), (3, true, 262), (5, true, 306), (6, true, 206), (8, true, 206), (9, true, 100), (10, true, 56), (11, true, 6), (12, true, 94), (13, true, 56), (15, true, 306), (16, true, 76), (18, true, 100), (19, true, 56), (20, true, 76), (22, true, 1604), (24, true, 206), (25, true, 100), (26, true, 206), (28, true, 56), (29, true, 44), (30, true, 62), (31, true, 100), (32, true, 56), (33, true, 94), (34, true, 262), (35, true, 100), (36, true, 176), (39, true, 56), (41, true, 156), (42, true, 56), (43, true, 76), (45, true, 100), (46, true, 176), (49, true, 56), (50, true, 156), (52, true, 56), (53, true, 76), (55, true, 176), (57, true, 54), (58, true, 22), (59, true, 382), (63, true, 56), (65, true, 232), (67, true, 18), (68, true, 38), (70, true, 76), (71, true, 76), (73, true, 24), (75, true, 52), (76, true, 206), (77, true, 38), (78, true, 65), (79, true, 262), (80, true, 262), (81, true, 286), (82, true, 362), (83, true, 362), (84, true, 206), (85, true, 56), (86, true, 100), (87, true, 306), (88, false, 1604)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J101t3_sparse0)
    (cert := [(0, true, 124), (5, true, 94), (6, true, 86), (8, true, 94), (10, true, 30), (13, true, 30), (15, true, 94), (16, true, 8), (19, true, 30), (20, true, 8), (23, true, 94), (24, true, 94), (26, true, 94), (27, true, 30), (29, true, 94), (32, true, 30), (33, true, 30), (34, true, 124), (37, true, 8), (38, true, 8), (39, true, 22), (40, true, 30), (42, true, 30), (44, true, 8), (47, true, 8), (49, true, 30), (51, true, 30), (52, true, 30), (53, true, 8), (56, true, 8), (58, true, 8), (60, true, 70), (61, true, 32), (63, true, 30), (64, true, 34), (66, true, 4), (67, true, 26), (68, true, 4), (70, true, 8), (71, true, 8), (75, true, 8), (76, true, 94), (77, true, 4), (78, true, 43), (79, true, 124), (80, true, 124), (81, true, 116), (82, true, 124), (83, true, 124), (84, true, 94), (85, true, 30), (87, true, 94), (88, true, 94)])
    (bcert := [(246, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

