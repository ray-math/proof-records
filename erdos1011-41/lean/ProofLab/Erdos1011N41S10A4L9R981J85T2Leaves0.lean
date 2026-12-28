import ProofLab.Erdos1011N41S10A4L9R981J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l9_R981J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 981 85 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 981 85 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l9_R981J85t2_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 6), (4, true, 1), (5, true, 5), (6, true, 6), (7, true, 1), (8, true, 5), (9, true, 7), (10, true, 5), (11, true, 2), (12, true, 4), (13, true, 1), (14, true, 5), (15, true, 1), (16, true, 5), (17, true, 3), (18, true, 8), (19, true, 1), (20, true, 6), (21, true, 4), (22, true, 2), (23, true, 6), (24, true, 4), (25, true, 8), (26, true, 3)])
    (bcert := [(185, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l9_R981J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
