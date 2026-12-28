import ProofLab.Erdos1011N41S10A5L7R471J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t3_sparse0)
    (cert := [(10, true, 6), (11, true, 2), (12, true, 4), (13, true, 6), (14, true, 18), (16, true, 6), (18, true, 6), (19, true, 4), (20, true, 8), (23, true, 6), (25, true, 6), (30, true, 6), (36, true, 6), (38, true, 2), (39, true, 4), (40, true, 2), (41, true, 4), (42, true, 4), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 4), (47, true, 2), (48, true, 3), (52, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R471J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t3_sparse0)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 9), (3, true, 9), (4, true, 9), (5, true, 18), (6, true, 18), (7, true, 9), (8, true, 18), (9, true, 18), (10, true, 30), (11, true, 18), (12, true, 30), (13, true, 48), (15, true, 18), (16, true, 40), (17, true, 8), (18, true, 48), (19, true, 28), (20, true, 58), (21, true, 10), (22, true, 18), (23, true, 12), (24, true, 18), (26, true, 12), (27, true, 18), (28, true, 18), (29, true, 6), (31, true, 18), (32, true, 6), (33, true, 18), (34, true, 18), (35, true, 12), (37, true, 18), (38, true, 38), (39, true, 10), (41, true, 48), (42, true, 38), (43, true, 58), (44, true, 40), (45, true, 58), (46, true, 20), (47, true, 10), (48, true, 24), (49, true, 18), (50, true, 18), (51, true, 18), (52, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R471J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
