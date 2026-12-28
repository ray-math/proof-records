import ProofLab.Erdos1011N41S10A5L7R501J149T4Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t4_sparse9)
    (cert := [(0, true, 4), (1, true, 1), (2, true, 5), (3, true, 6), (4, true, 10), (5, true, 5), (6, true, 10), (7, true, 1), (8, true, 5), (9, true, 5), (10, true, 9), (11, true, 10), (12, true, 10), (13, true, 5), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 5), (18, true, 5), (19, true, 4), (20, true, 5), (21, true, 4), (22, true, 5), (23, true, 10), (24, true, 10), (25, true, 5), (26, true, 10), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 5), (31, true, 10), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 2), (36, true, 2), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 10), (41, true, 5), (42, true, 5), (43, true, 5), (44, true, 5), (45, true, 5), (46, true, 4), (47, true, 1), (48, true, 10), (49, true, 10), (50, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
