import ProofLab.Erdos1011N41S10A6L5StarR255J225T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J225t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 225 2 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 225 2 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J225t2_sparse1)
    (cert := [(0, true, 42), (1, true, 112), (2, true, 112), (3, true, 112), (4, true, 112), (5, true, 112), (6, true, 112), (7, true, 112), (8, true, 112), (9, true, 112), (10, true, 35), (11, true, 35), (12, true, 35), (13, true, 35), (14, true, 64), (15, true, 112), (16, true, 112), (17, true, 112), (18, true, 35), (19, true, 35), (20, true, 35), (21, true, 35), (22, true, 48), (23, true, 16), (24, true, 77), (25, true, 70), (26, true, 70), (27, true, 77), (28, true, 14), (29, true, 77), (30, true, 56), (31, true, 7), (32, true, 63), (33, true, 77), (34, true, 70), (35, true, 70), (36, true, 7), (37, true, 7), (38, true, 56), (39, true, 48), (40, true, 16), (41, true, 64), (42, true, 64), (43, true, 64), (44, true, 96), (45, true, 48), (46, true, 32), (47, true, 35), (48, true, 8), (49, true, 13), (50, true, 112), (51, true, 112), (52, true, 112), (53, true, 112), (54, true, 112), (55, true, 112), (56, true, 70), (57, true, 336)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J225t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
