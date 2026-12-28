import ProofLab.Erdos1011N41S9A4L7R183J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R183J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 183 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 183 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R183J21t2_sparse0)
    (cert := [(0, true, 36), (1, true, 22), (2, true, 22), (3, true, 14), (4, true, 14), (5, true, 36), (6, true, 22), (7, true, 36), (8, true, 36), (9, true, 36), (10, true, 36), (11, true, 8), (12, true, 18), (13, true, 36), (14, true, 36), (15, true, 20), (16, true, 16), (17, true, 36), (18, true, 18), (19, true, 36), (20, true, 30), (21, true, 6), (22, true, 24), (23, true, 44), (24, true, 14), (25, true, 8), (26, true, 36), (27, true, 18), (28, true, 8), (29, true, 28), (30, true, 36), (31, true, 44), (32, true, 38), (33, true, 8), (34, true, 9), (35, true, 18), (36, true, 22), (37, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R183J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
