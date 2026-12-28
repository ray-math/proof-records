import ProofLab.Erdos1011N41S9A4L7R175J137T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R175J137t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 175 137 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 175 137 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R175J137t2_sparse0)
    (cert := [(0, true, 16), (1, true, 4), (2, true, 12), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 12), (8, true, 4), (9, true, 4), (10, true, 13), (11, true, 13), (12, true, 3), (13, true, 10), (14, true, 13), (15, true, 13), (16, true, 3), (17, true, 10), (18, true, 16), (19, true, 16), (20, true, 1), (21, true, 3), (22, true, 16), (23, true, 3), (24, true, 6), (25, true, 5), (26, true, 4), (27, true, 16), (28, true, 12), (29, true, 8), (30, true, 16), (31, true, 4), (32, true, 4), (33, true, 16), (34, true, 3), (35, true, 7), (36, true, 16), (37, true, 16), (38, true, 16), (39, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R175J137t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
