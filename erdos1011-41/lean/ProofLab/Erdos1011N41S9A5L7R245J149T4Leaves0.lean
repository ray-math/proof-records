import ProofLab.Erdos1011N41S9A5L7R245J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R245J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 245 149 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 245 149 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R245J149t4_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 24), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 4), (15, true, 6), (16, true, 8), (17, true, 8), (18, true, 7), (19, true, 1), (20, true, 1), (21, true, 4), (22, true, 8), (23, true, 7), (24, true, 8), (25, true, 6), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 1), (31, true, 15), (32, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R245J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
