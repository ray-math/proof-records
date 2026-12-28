import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse23)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 1), (4, true, 10), (5, true, 7), (6, true, 2), (7, true, 10), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 4), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 10), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 10), (29, true, 3), (30, true, 10), (31, true, 3), (32, true, 7), (33, true, 5), (34, true, 7), (35, true, 1), (36, true, 4), (37, true, 9), (38, true, 10), (39, true, 1), (40, true, 9), (41, true, 3), (42, true, 2), (43, true, 10), (44, true, 10), (45, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
