import ProofLab.Erdos1011N41S10A6L5StarR253J101T7Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t7_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 7 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 7 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t7_sparse0)
    (cert := [(0, true, 126), (1, true, 63), (2, true, 63), (3, true, 63), (4, true, 63), (5, true, 126), (6, true, 38), (7, true, 63), (8, true, 126), (9, true, 126), (10, true, 126), (11, true, 126), (12, true, 14), (13, true, 114), (14, true, 12), (15, true, 38), (16, true, 88), (17, true, 70), (18, true, 28), (19, true, 42), (20, true, 88), (21, true, 70), (22, true, 70), (23, true, 70), (24, true, 50), (25, true, 38), (26, true, 70), (27, true, 70), (28, true, 14), (29, true, 126), (30, true, 56), (31, true, 14), (32, true, 70), (33, true, 98), (34, true, 56), (35, true, 56), (36, true, 88), (37, true, 38), (38, true, 38), (39, true, 12), (40, true, 76), (41, true, 12), (42, true, 88), (43, true, 88), (44, true, 126), (45, true, 102), (46, true, 28), (47, true, 42), (48, true, 126), (49, true, 28), (50, true, 56), (51, true, 18), (52, true, 52), (53, true, 126), (54, true, 88), (55, true, 126), (56, true, 126), (57, true, 63)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
