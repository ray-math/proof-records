import ProofLab.Erdos1011N41S10A6L5StarR239J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t3_sparse2)
    (cert := [(0, true, 117), (1, true, 117), (2, true, 117), (3, true, 117), (4, true, 234), (5, true, 234), (6, true, 234), (7, true, 234), (8, true, 117), (9, true, 234), (10, true, 234), (11, true, 234), (12, true, 234), (13, true, 72), (14, true, 72), (15, true, 234), (16, true, 234), (17, true, 234), (18, true, 234), (19, true, 234), (20, true, 72), (21, true, 72), (22, true, 234), (23, true, 78), (24, true, 26), (25, true, 130), (26, true, 234), (27, true, 26), (28, true, 182), (29, true, 260), (30, true, 18), (31, true, 54), (32, true, 72), (33, true, 36), (34, true, 36), (35, true, 72), (36, true, 72), (37, true, 72), (38, true, 216), (39, true, 90), (40, true, 72), (41, true, 126), (42, true, 90), (43, true, 90), (44, true, 234), (45, true, 26), (46, true, 260), (47, true, 26), (48, true, 26), (49, true, 130), (50, true, 26), (51, true, 260), (52, true, 36), (53, true, 81), (54, true, 234), (55, true, 234), (56, true, 234), (57, true, 117), (58, true, 234), (59, true, 468)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
