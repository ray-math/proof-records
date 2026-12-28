import ProofLab.Erdos1011N41S10A5L5R239J101T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J101t5_sparse0)
    (cert := [(0, true, 198), (1, true, 99), (2, true, 99), (3, true, 198), (4, true, 99), (5, true, 99), (6, true, 198), (7, true, 99), (8, true, 99), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 198), (13, true, 198), (14, true, 99), (15, true, 22), (16, true, 176), (17, true, 126), (18, true, 126), (19, true, 198), (20, true, 176), (21, true, 22), (22, true, 126), (23, true, 126), (24, true, 198), (25, true, 198), (26, true, 198), (27, true, 220), (28, true, 44), (29, true, 132), (30, true, 126), (31, true, 126), (32, true, 72), (33, true, 54), (34, true, 18), (35, true, 36), (36, true, 72), (37, true, 72), (38, true, 54), (39, true, 126), (40, true, 18), (41, true, 72), (42, true, 36), (43, true, 198), (44, true, 220), (45, true, 44), (46, true, 22), (47, true, 22), (48, true, 88), (49, true, 22), (50, true, 220), (51, true, 27), (52, true, 72), (53, true, 99), (54, true, 99), (55, true, 99)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
