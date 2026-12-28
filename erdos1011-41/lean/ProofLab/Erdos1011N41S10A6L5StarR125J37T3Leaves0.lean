import ProofLab.Erdos1011N41S10A6L5StarR125J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 37 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 37 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J37t3_sparse0)
    (cert := [(0, true, 7), (1, true, 1), (2, true, 7), (3, true, 14), (4, true, 7), (5, true, 7), (6, true, 14), (7, true, 7), (8, true, 14), (9, true, 14), (10, true, 70), (11, true, 6), (12, true, 6), (13, true, 2), (14, true, 4), (15, true, 6), (16, true, 14), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 14), (22, true, 14), (23, true, 14), (24, true, 14), (25, true, 14), (26, true, 14), (27, true, 14), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 14), (32, true, 14), (33, true, 8), (34, true, 8), (35, true, 8), (36, true, 14), (37, true, 14), (38, true, 10), (39, true, 14), (40, true, 14), (41, true, 14), (42, true, 14), (43, true, 14), (44, true, 14), (45, true, 3), (46, true, 39), (47, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
