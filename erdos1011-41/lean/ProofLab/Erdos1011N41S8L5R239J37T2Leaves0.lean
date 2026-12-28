import ProofLab.Erdos1011N41S8L5R239J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J37t2_sparse0)
    (cert := [(0, true, 72), (1, true, 8), (2, true, 72), (3, true, 72), (4, true, 138), (5, true, 88), (6, true, 88), (7, true, 56), (8, true, 16), (9, true, 72), (10, true, 72), (11, true, 16), (12, true, 88), (13, true, 66), (14, true, 72), (15, true, 16), (16, true, 16), (17, true, 16), (18, true, 72), (19, true, 16), (20, true, 88), (21, true, 66), (22, true, 72), (23, true, 16), (24, true, 16), (25, true, 16), (26, true, 72), (27, true, 16), (28, true, 66), (29, true, 22), (30, true, 22), (31, true, 22), (32, true, 16), (33, true, 8), (34, true, 8), (35, true, 16), (36, true, 33), (37, true, 72), (38, true, 32), (39, true, 80), (40, true, 72), (41, true, 16)])
    (bcert := [(118, false, 50), (180, false, 50), (244, false, 50)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
