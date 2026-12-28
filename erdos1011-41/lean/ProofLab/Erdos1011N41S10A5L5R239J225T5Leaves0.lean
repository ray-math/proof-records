import ProofLab.Erdos1011N41S10A5L5R239J225T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J225t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 225 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 225 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J225t5_sparse0)
    (cert := [(0, true, 110), (1, true, 110), (2, true, 110), (3, true, 110), (4, true, 110), (5, true, 110), (6, true, 110), (7, true, 110), (8, true, 110), (9, true, 88), (10, true, 22), (11, true, 110), (12, true, 70), (13, true, 40), (14, true, 30), (15, true, 110), (16, true, 110), (17, true, 50), (18, true, 20), (19, true, 40), (20, true, 30), (21, true, 110), (22, true, 110), (23, true, 110), (24, true, 22), (25, true, 132), (26, true, 44), (27, true, 22), (28, true, 22), (29, true, 22), (30, true, 110), (31, true, 110), (32, true, 70), (33, true, 70), (34, true, 60), (35, true, 10), (36, true, 50), (37, true, 20), (38, true, 70), (39, true, 70), (40, true, 60), (41, true, 10), (42, true, 35), (43, true, 20), (44, true, 110), (45, true, 110), (46, true, 110), (47, true, 110), (48, true, 110), (49, true, 110), (50, true, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J225t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
