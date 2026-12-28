import ProofLab.Erdos1011N41S9A6L5EdgeR63J37T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 3 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 3 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t3_sparse1)
    (cert := [(0, true, 210), (1, true, 210), (2, true, 28), (3, true, 238), (4, true, 210), (5, true, 420), (6, true, 238), (7, true, 238), (8, true, 238), (9, true, 238), (10, true, 238), (11, true, 238), (12, true, 28), (13, true, 28), (14, true, 28), (15, true, 28), (16, true, 28), (17, true, 28), (18, true, 34), (19, true, 28), (20, true, 28), (21, true, 28), (22, true, 238), (23, true, 238), (24, true, 28), (25, true, 34), (26, true, 28), (27, true, 28), (28, true, 34), (29, true, 14), (30, true, 14), (31, true, 210), (32, true, 210), (33, true, 210), (34, true, 34), (35, true, 210), (36, true, 210), (37, true, 210), (38, true, 210), (39, true, 210), (40, true, 210), (41, true, 28), (42, true, 34), (43, true, 34), (44, true, 170), (45, true, 176), (46, true, 142), (47, true, 176), (48, true, 28), (49, true, 17), (50, true, 298), (51, true, 238), (52, true, 210), (53, true, 210), (54, true, 28), (55, true, 476)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
