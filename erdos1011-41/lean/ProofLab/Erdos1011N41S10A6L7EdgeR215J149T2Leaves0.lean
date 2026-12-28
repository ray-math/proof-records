import ProofLab.Erdos1011N41S10A6L7EdgeR215J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R215J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 215 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 215 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R215J149t2_sparse0)
    (cert := [(0, true, 27), (1, true, 27), (2, true, 27), (3, true, 27), (4, true, 27), (5, true, 27), (6, true, 27), (7, true, 63), (8, true, 27), (9, true, 27), (10, true, 15), (11, true, 58), (12, true, 17), (13, true, 58), (14, true, 32), (15, true, 58), (16, true, 32), (17, true, 41), (18, true, 49), (19, true, 31), (20, true, 43), (21, true, 58), (22, true, 26), (23, true, 58), (24, true, 26), (25, true, 27), (26, true, 27), (27, true, 27), (28, true, 9), (29, true, 27), (30, true, 9), (31, true, 27), (32, true, 27), (33, true, 27), (34, true, 18), (35, true, 27), (36, true, 18), (37, true, 27), (38, true, 27), (39, true, 9), (40, true, 27), (41, true, 45), (42, true, 27), (43, true, 27), (44, true, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R215J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
