import ProofLab.Erdos1011N41S10A5L7R949J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R949J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 949 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 949 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R949J149t2_sparse0)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 36), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 36), (11, true, 18), (12, true, 18), (13, true, 36), (14, true, 18), (15, true, 36), (16, true, 18), (17, true, 18), (18, true, 36), (19, true, 18), (20, true, 36), (21, true, 36), (22, true, 18), (23, true, 18), (24, true, 36), (25, true, 54), (26, true, 54), (27, true, 2), (28, true, 8), (29, true, 44), (30, true, 62), (31, true, 8), (32, true, 38), (33, true, 54), (34, true, 54), (35, true, 22), (36, true, 8), (37, true, 24), (38, true, 8), (39, true, 62), (40, true, 38), (41, true, 26), (42, true, 18), (43, true, 62), (44, true, 27), (45, true, 18), (46, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R949J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
