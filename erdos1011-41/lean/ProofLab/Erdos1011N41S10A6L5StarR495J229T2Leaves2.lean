import ProofLab.Erdos1011N41S10A6L5StarR495J229T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R495J229t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 495 229 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 495 229 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R495J229t2_sparse2)
    (cert := [(0, true, 11), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 12), (5, true, 12), (6, true, 1), (7, true, 12), (8, true, 12), (9, true, 6), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 6), (16, true, 1), (17, true, 1), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 12), (25, true, 6), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 10), (35, true, 3), (36, true, 1), (37, true, 3), (38, true, 10), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 12), (44, true, 1), (45, true, 5), (46, true, 12), (47, true, 12), (48, true, 11), (49, true, 12), (50, true, 12), (51, true, 12), (52, true, 12), (53, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R495J229t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
