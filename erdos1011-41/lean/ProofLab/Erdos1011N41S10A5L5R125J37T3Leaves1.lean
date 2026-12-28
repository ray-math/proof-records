import ProofLab.Erdos1011N41S10A5L5R125J37T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 3 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 3 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t3_sparse1)
    (cert := [(0, true, 21), (1, true, 21), (2, true, 21), (3, true, 21), (4, true, 21), (5, true, 21), (6, true, 21), (7, true, 21), (8, true, 91), (9, true, 15), (10, true, 9), (11, true, 21), (12, true, 21), (13, true, 9), (14, true, 15), (15, true, 6), (16, true, 18), (17, true, 12), (18, true, 12), (19, true, 21), (20, true, 21), (21, true, 21), (22, true, 21), (23, true, 21), (24, true, 7), (25, true, 21), (26, true, 21), (27, true, 21), (28, true, 21), (29, true, 7), (30, true, 21), (31, true, 18), (32, true, 6), (33, true, 21), (34, true, 3), (35, true, 21), (36, true, 3), (37, true, 21), (38, true, 21), (39, true, 21), (40, true, 21), (41, true, 21), (42, true, 7), (43, true, 24), (44, true, 32), (45, true, 21), (46, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
