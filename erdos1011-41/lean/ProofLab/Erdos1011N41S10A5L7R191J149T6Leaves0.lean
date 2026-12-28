import ProofLab.Erdos1011N41S10A5L7R191J149T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 6 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 6 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t6_sparse0)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (8, true, 198), (9, true, 198), (10, true, 72), (11, true, 126), (12, true, 198), (13, true, 198), (14, true, 198), (15, true, 54), (16, true, 72), (17, true, 126), (18, true, 88), (19, true, 110), (20, true, 22), (21, true, 176), (22, true, 126), (23, true, 108), (24, true, 18), (25, true, 66), (26, true, 132), (27, true, 198), (28, true, 90), (29, true, 36), (30, true, 126), (31, true, 72), (32, true, 220), (33, true, 154), (34, true, 22), (35, true, 220), (36, true, 44), (37, true, 110), (38, true, 22), (39, true, 22), (40, true, 220), (41, true, 54), (42, true, 72), (43, true, 72), (44, true, 54), (45, true, 54), (46, true, 72), (47, true, 126), (48, true, 126), (49, true, 126), (50, true, 63), (51, true, 36), (52, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
