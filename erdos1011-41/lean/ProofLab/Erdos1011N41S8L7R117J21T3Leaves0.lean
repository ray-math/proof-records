import ProofLab.Erdos1011N41S8L7R117J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R117J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 117 21 3 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 117 21 3 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R117J21t3_sparse0)
    (cert := [(0, true, 2), (2, true, 1), (3, true, 1), (4, true, 2), (6, true, 3), (7, true, 2), (10, true, 2), (11, true, 4), (14, true, 1), (15, true, 3), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 1), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (37, true, 25), (39, true, 6), (40, true, 1), (41, true, 6), (44, true, 12), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 3), (52, true, 2), (53, true, 1), (54, false, 25)])
    (bcert := [(142, false, 2), (262, false, 6), (270, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R117J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R117J21t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 117 21 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 117 21 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R117J21t3_sparse0)
    (cert := [(0, true, 2), (1, true, 4), (5, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 2), (13, true, 4), (20, true, 2), (21, true, 4), (22, true, 4), (23, true, 2), (24, true, 28), (25, true, 6), (26, true, 4), (27, true, 2), (28, true, 6), (31, true, 14), (34, true, 4), (36, true, 4), (38, true, 4), (42, true, 4), (43, true, 4), (49, true, 3), (50, true, 1), (51, true, 4), (52, true, 4), (54, true, 4), (55, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R117J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
