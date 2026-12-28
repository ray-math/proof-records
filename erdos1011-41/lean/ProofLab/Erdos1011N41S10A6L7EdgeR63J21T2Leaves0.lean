import ProofLab.Erdos1011N41S10A6L7EdgeR63J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R63J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 63 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 63 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R63J21t2_sparse0)
    (cert := [(0, true, 44), (1, true, 44), (2, true, 44), (3, true, 44), (4, true, 44), (5, true, 44), (6, true, 44), (7, true, 44), (8, true, 44), (9, true, 24), (10, true, 44), (11, true, 98), (12, true, 44), (13, true, 44), (14, true, 44), (15, true, 20), (16, true, 20), (17, true, 4), (18, true, 16), (19, true, 20), (20, true, 20), (21, true, 20), (22, true, 20), (23, true, 20), (24, true, 44), (25, true, 44), (26, true, 44), (27, true, 10), (28, true, 20), (29, true, 44), (30, true, 44), (31, true, 44), (32, true, 24), (33, true, 6), (34, true, 44), (35, true, 44), (36, true, 24), (37, true, 24), (38, true, 24), (39, true, 2), (40, true, 44), (41, true, 44), (42, true, 44), (43, true, 10), (44, true, 10), (45, true, 61), (46, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R63J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
