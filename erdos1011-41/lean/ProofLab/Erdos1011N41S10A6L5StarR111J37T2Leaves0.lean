import ProofLab.Erdos1011N41S10A6L5StarR111J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R111J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 111 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 111 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R111J37t2_sparse0)
    (cert := [(0, true, 44), (1, true, 44), (2, true, 44), (3, true, 44), (4, true, 44), (5, true, 44), (6, true, 44), (7, true, 44), (8, true, 44), (9, true, 16), (10, true, 44), (11, true, 102), (12, true, 28), (13, true, 16), (14, true, 28), (15, true, 28), (16, true, 28), (17, true, 28), (18, true, 16), (19, true, 6), (20, true, 6), (21, true, 28), (22, true, 12), (23, true, 16), (24, true, 28), (25, true, 32), (26, true, 16), (27, true, 38), (28, true, 44), (29, true, 44), (30, true, 44), (31, true, 44), (32, true, 44), (33, true, 14), (34, true, 28), (35, true, 30), (36, true, 44), (37, true, 44), (38, true, 28), (39, true, 16), (40, true, 44), (41, true, 38), (42, true, 16), (43, true, 16), (44, true, 44), (45, true, 28), (46, true, 45), (47, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R111J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
