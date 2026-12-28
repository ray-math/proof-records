import ProofLab.Erdos1011N41S10A5L9R351J85T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R351J85t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 351 85 3 ++ [⟨[(392, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 351 85 3 ++ [⟨[(392, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R351J85t3_sparse1)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 5), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 2), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 2), (20, true, 3), (21, true, 1), (22, true, 3), (23, true, 1), (24, true, 1), (25, true, 3), (26, true, 3), (27, true, 2), (28, true, 3), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 4), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 3)])
    (bcert := [(262, false, 5), (268, false, 2), (646, false, 2), (652, false, 8), (748, false, 4), (774, false, 16), (780, false, 16), (782, false, 5), (900, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R351J85t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
