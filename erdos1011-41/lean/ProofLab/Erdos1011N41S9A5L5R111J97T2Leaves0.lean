import ProofLab.Erdos1011N41S9A5L5R111J97T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R111J97t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 97 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 97 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R111J97t2_sparse0)
    (cert := [(0, true, 110), (1, true, 110), (2, true, 110), (3, true, 110), (4, true, 110), (5, true, 110), (6, true, 110), (7, true, 110), (8, true, 110), (9, true, 30), (10, true, 30), (11, true, 22), (12, true, 44), (13, true, 44), (14, true, 22), (15, true, 88), (16, true, 30), (17, true, 30), (18, true, 22), (19, true, 88), (20, true, 110), (21, true, 110), (22, true, 22), (23, true, 110), (24, true, 132), (25, true, 88), (26, true, 132), (27, true, 30), (28, true, 20), (29, true, 10), (30, true, 30), (31, true, 20), (32, true, 10), (33, true, 30), (34, true, 80), (35, true, 60), (36, true, 70), (37, true, 70), (38, true, 30), (39, true, 25), (40, true, 110), (41, true, 110), (42, true, 110), (43, true, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R111J97t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
