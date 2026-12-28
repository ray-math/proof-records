import ProofLab.Erdos1011N41S8L5R61J37T6Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t6_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 6 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 6 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t6_sparse1)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 8), (3, true, 24), (4, true, 16), (5, true, 14), (6, true, 14), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 24), (11, true, 24), (12, true, 8), (13, true, 6), (14, true, 14), (15, true, 8), (16, true, 8), (17, true, 16), (18, true, 14), (19, true, 10), (20, true, 4), (21, true, 24), (22, true, 10), (23, true, 4), (24, true, 16), (25, true, 16), (26, true, 6), (27, true, 16), (28, true, 16), (29, true, 16), (30, true, 16), (31, true, 16), (32, true, 8), (33, true, 7), (34, true, 1), (35, true, 4), (36, true, 24), (37, true, 24), (38, true, 24), (39, true, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t6_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
