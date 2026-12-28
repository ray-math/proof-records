import ProofLab.Erdos1011N41S10A5L5R511J229T2Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R511J229t2_sparse10)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 5), (5, true, 5), (6, true, 10), (7, true, 10), (8, true, 5), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 15), (14, true, 10), (15, true, 25), (16, true, 10), (17, true, 25), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 25), (23, true, 10), (24, true, 10), (25, true, 5), (26, true, 5), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 8), (31, true, 2), (32, true, 4), (33, true, 4), (34, true, 2), (35, true, 4), (36, true, 4), (37, true, 10), (38, true, 10), (39, true, 6), (40, true, 4), (41, true, 5), (42, true, 20), (43, true, 5), (44, true, 15), (45, true, 10), (46, true, 25), (47, true, 25), (48, true, 25), (49, true, 25), (50, true, 15), (51, true, 10), (52, true, 25), (53, true, 25), (54, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R511J229t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
