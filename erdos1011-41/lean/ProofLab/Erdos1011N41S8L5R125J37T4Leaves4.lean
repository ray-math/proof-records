import ProofLab.Erdos1011N41S8L5R125J37T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t4_sparse4)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 2), (3, true, 6), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 2), (8, true, 8), (9, true, 8), (10, true, 2), (11, true, 6), (12, true, 2), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 2), (23, true, 6), (24, true, 8), (25, true, 2), (26, true, 1), (27, true, 7), (28, true, 8), (29, true, 6), (30, true, 8), (31, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
