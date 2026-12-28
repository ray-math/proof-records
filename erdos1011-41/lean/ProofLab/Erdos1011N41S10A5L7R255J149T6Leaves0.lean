import ProofLab.Erdos1011N41S10A5L7R255J149T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 6 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 6 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t6_sparse0)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (9, true, 24), (10, true, 24), (11, true, 24), (12, true, 30), (13, true, 24), (14, true, 8), (15, true, 8), (16, true, 24), (17, true, 24), (18, true, 24), (19, true, 6), (20, true, 24), (21, true, 24), (22, true, 6), (23, true, 16), (24, true, 16), (25, true, 24), (26, true, 24), (27, true, 6), (28, true, 24), (29, true, 24), (30, true, 6), (31, true, 24), (32, true, 8), (33, true, 16), (34, true, 16), (35, true, 24), (36, true, 8), (37, true, 5), (38, true, 22), (39, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
