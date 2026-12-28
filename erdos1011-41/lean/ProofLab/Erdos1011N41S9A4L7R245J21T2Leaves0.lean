import ProofLab.Erdos1011N41S9A4L7R245J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R245J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 245 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 245 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R245J21t2_sparse0)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 20), (4, true, 8), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 8), (9, true, 14), (10, true, 20), (11, true, 8), (12, true, 14), (13, true, 6), (14, true, 14), (15, true, 6), (16, true, 28), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 20), (21, true, 2), (22, true, 20), (23, true, 14), (24, true, 14), (25, true, 14), (26, true, 4), (27, true, 18), (28, true, 20), (29, true, 21), (30, true, 14), (31, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R245J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
