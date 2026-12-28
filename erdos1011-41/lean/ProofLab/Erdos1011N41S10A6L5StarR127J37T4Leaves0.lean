import ProofLab.Erdos1011N41S10A6L5StarR127J37T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J37t4_sparse0)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 144), (9, true, 34), (10, true, 34), (11, true, 34), (12, true, 60), (13, true, 54), (14, true, 54), (15, true, 54), (16, true, 10), (17, true, 10), (18, true, 18), (19, true, 18), (20, true, 18), (21, true, 60), (22, true, 48), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 18), (27, true, 18), (28, true, 18), (29, true, 18), (30, true, 18), (31, true, 18), (32, true, 50), (33, true, 50), (34, true, 50), (35, true, 12), (36, true, 6), (37, true, 6), (38, true, 26), (39, true, 26), (40, true, 81), (41, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
