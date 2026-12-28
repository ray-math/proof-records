import ProofLab.Erdos1011N41S9A5L7R215J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R215J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 215 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 215 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R215J149t2_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 5), (7, true, 3), (8, true, 3), (9, true, 2), (10, true, 3), (11, true, 3), (12, true, 1), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 2), (17, true, 3), (18, true, 3), (19, true, 2), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 1), (24, true, 1), (25, true, 3), (26, true, 4), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 3)])
    (bcert := [(142, false, 5), (390, false, 1), (398, false, 16), (428, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R215J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
