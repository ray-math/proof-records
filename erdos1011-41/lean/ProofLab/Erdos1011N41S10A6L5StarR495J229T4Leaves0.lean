import ProofLab.Erdos1011N41S10A6L5StarR495J229T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R495J229t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 495 229 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 495 229 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R495J229t4_sparse0)
    (cert := [(0, true, 35), (1, true, 70), (2, true, 35), (3, true, 35), (4, true, 35), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 35), (10, true, 70), (11, true, 70), (12, true, 70), (13, true, 70), (14, true, 70), (15, true, 70), (16, true, 40), (17, true, 40), (18, true, 10), (19, true, 40), (20, true, 40), (21, true, 10), (22, true, 42), (23, true, 32), (24, true, 36), (25, true, 70), (26, true, 70), (27, true, 40), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 32), (32, true, 36), (33, true, 42), (34, true, 12), (35, true, 82), (36, true, 10), (37, true, 5), (38, true, 30), (39, true, 70), (40, true, 70), (41, true, 70), (42, true, 70), (43, true, 70), (44, true, 70), (45, true, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R495J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
