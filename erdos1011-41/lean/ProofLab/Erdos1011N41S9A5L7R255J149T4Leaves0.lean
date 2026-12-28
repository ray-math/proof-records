import ProofLab.Erdos1011N41S9A5L7R255J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t4_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 1), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 9), (11, true, 3), (12, true, 3), (13, true, 2), (14, true, 3), (15, true, 2), (16, true, 2), (17, true, 1), (18, true, 1), (19, true, 3), (20, true, 2), (21, true, 2), (22, true, 1), (23, true, 1), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 1), (29, true, 5), (30, true, 3)])
    (bcert := [(358, false, 4), (364, false, 4), (388, false, 4), (420, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
