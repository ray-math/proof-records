import ProofLab.Erdos1011N41S9A4L7R245J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R245J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 245 149 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 245 149 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R245J149t4_sparse0)
    (cert := [(0, true, 10), (1, true, 4), (2, true, 6), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 2), (7, true, 10), (8, true, 10), (9, true, 8), (10, true, 4), (11, true, 4), (12, true, 10), (13, true, 10), (14, true, 6), (15, true, 2), (16, true, 8), (17, true, 8), (18, true, 10), (19, true, 8), (20, true, 6), (21, true, 2), (22, true, 10), (23, true, 6), (24, true, 2), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 4), (32, true, 1), (33, true, 10), (34, true, 10), (35, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R245J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
