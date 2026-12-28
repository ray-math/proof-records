import ProofLab.Erdos1011N41S9A5L7R503J405T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R503J405t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 503 405 2 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 503 405 2 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R503J405t2_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 10), (8, true, 9), (9, true, 9), (10, true, 1), (12, true, 7), (13, true, 7), (14, true, 3), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 28), (22, true, 3), (25, true, 3), (28, true, 3), (31, true, 3), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 3), (37, true, 3), (38, true, 1), (39, true, 2), (40, true, 3), (42, true, 2), (43, true, 10), (47, true, 1), (48, true, 6), (50, true, 1), (51, true, 3), (52, true, 4), (54, true, 1), (57, true, 3), (59, true, 3), (60, true, 2), (62, true, 1), (64, true, 3), (66, true, 6), (67, true, 6), (68, true, 10), (69, true, 8), (70, true, 10), (72, true, 10), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 6), (77, true, 3), (78, true, 1), (79, false, 28)])
    (bcert := [(102, false, 6), (110, false, 8), (132, false, 6), (134, false, 3), (140, false, 9), (142, false, 24), (164, false, 6), (166, false, 5), (172, false, 11), (174, false, 24)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R503J405t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R503J405t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 503 405 2 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 503 405 2 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R503J405t2_sparse0)
    (cert := [(1, true, 17), (2, true, 13), (3, true, 13), (5, true, 13), (6, true, 39), (7, true, 17), (9, true, 17), (11, true, 17), (12, true, 13), (13, true, 13), (14, true, 4), (20, true, 39), (21, true, 4), (23, true, 26), (24, true, 4), (26, true, 3), (27, true, 1), (29, true, 1), (30, true, 3), (36, true, 4), (37, true, 4), (38, true, 4), (40, true, 4), (41, true, 17), (44, true, 17), (45, true, 1), (46, true, 17), (48, true, 13), (49, true, 13), (51, true, 13), (52, true, 4), (53, true, 9), (55, true, 3), (56, true, 1), (58, true, 4), (61, true, 4), (63, true, 4), (65, true, 26), (67, true, 26), (68, true, 17), (69, true, 17), (70, true, 17), (71, true, 43), (73, true, 16), (74, true, 17), (76, true, 13), (77, true, 4), (79, true, 39), (80, false, 26)])
    (bcert := [(102, false, 26), (110, false, 61), (132, false, 26), (134, false, 52), (140, false, 61), (142, false, 87), (164, false, 26), (166, false, 39), (172, false, 65), (174, false, 104)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R503J405t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
