import ProofLab.Erdos1011N41S10A5L7R431J393T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R431J393t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 431 393 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 431 393 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R431J393t4_sparse0)
    (cert := [(0, true, 40), (1, true, 20), (2, true, 20), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 30), (9, true, 20), (10, true, 10), (11, true, 20), (12, true, 30), (13, true, 70), (14, true, 70), (15, true, 70), (16, true, 70), (17, true, 70), (18, true, 70), (19, true, 30), (20, true, 70), (21, true, 38), (22, true, 24), (23, true, 38), (24, true, 38), (25, true, 78), (26, true, 8), (27, true, 78), (28, true, 14), (29, true, 20), (30, true, 10), (31, true, 40), (32, true, 20), (33, true, 40), (34, true, 10), (35, true, 40), (36, true, 30), (37, true, 20), (38, true, 30), (39, true, 20), (40, true, 35), (41, true, 40), (42, true, 40), (43, true, 40), (44, true, 40), (45, true, 40), (46, true, 40), (47, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R431J393t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
