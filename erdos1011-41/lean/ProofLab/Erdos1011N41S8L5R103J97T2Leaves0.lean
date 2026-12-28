import ProofLab.Erdos1011N41S8L5R103J97T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R103J97t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 103 97 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 103 97 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R103J97t2_sparse0)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 56), (6, true, 10), (7, true, 42), (8, true, 14), (9, true, 42), (10, true, 42), (11, true, 28), (12, true, 28), (13, true, 42), (14, true, 42), (15, true, 14), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 12), (21, true, 42), (22, true, 42), (23, true, 12), (24, true, 10), (25, true, 10), (26, true, 39), (27, true, 42), (28, true, 42), (29, true, 42), (30, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R103J97t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
