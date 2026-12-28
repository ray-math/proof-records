import ProofLab.Erdos1011N41S10A4L9R471J85T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l9_R471J85t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 471 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 471 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l9_R471J85t2_sparse1)
    (cert := [(0, true, 28), (1, true, 14), (2, true, 34), (3, true, 2), (4, true, 14), (5, true, 6), (6, true, 8), (7, true, 12), (8, true, 28), (9, true, 2), (10, true, 12), (11, true, 34), (12, true, 14), (13, true, 28), (14, true, 14), (15, true, 34), (16, true, 14), (17, true, 14), (18, true, 20), (19, true, 14), (20, true, 14), (21, true, 14), (22, true, 14), (23, true, 28), (24, true, 28), (25, true, 14), (26, true, 14), (27, true, 8), (28, true, 6), (29, true, 14), (30, true, 14), (31, true, 12), (32, true, 16), (33, true, 14), (34, true, 14), (35, true, 14), (36, true, 14), (37, true, 14), (38, true, 14), (39, true, 4), (40, true, 4), (41, true, 20), (42, true, 14), (43, true, 14), (44, true, 28), (45, true, 7), (46, true, 28), (47, true, 14), (48, true, 28), (49, true, 14), (50, true, 28), (51, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l9_R471J85t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
