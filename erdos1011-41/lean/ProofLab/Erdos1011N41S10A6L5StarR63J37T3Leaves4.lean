import ProofLab.Erdos1011N41S10A6L5StarR63J37T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 3 ++ [⟨[(841, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t3_sparse4)
    (cert := [(0, true, 6), (1, true, 5), (2, true, 6), (3, true, 6), (4, true, 5), (5, true, 1), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 4), (10, true, 4), (11, true, 2), (12, true, 2), (13, true, 1), (14, true, 4), (15, true, 4), (16, true, 2), (17, true, 2), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 4), (31, true, 2), (32, true, 2), (33, true, 4), (34, true, 1), (35, true, 4), (36, true, 2), (37, true, 2), (38, true, 4), (39, true, 1), (40, true, 6), (41, true, 2), (42, true, 2), (43, true, 1), (44, true, 4), (45, true, 6), (46, true, 6), (47, true, 4), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 6), (54, true, 1), (55, true, 71)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R63J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
