import ProofLab.Erdos1011N41S10A4L9R477J85T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l9_R477J85t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 477 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 477 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l9_R477J85t2_sparse1)
    (cert := [(0, true, 5), (1, true, 3), (2, true, 18), (3, true, 42), (4, true, 18), (5, true, 3), (6, true, 18), (7, true, 20), (8, true, 18), (9, true, 42), (10, true, 18), (11, true, 20), (12, true, 18), (13, true, 36), (14, true, 18), (15, true, 2), (16, true, 18), (17, true, 6), (18, true, 18), (19, true, 15), (20, true, 18), (21, true, 24), (22, true, 18), (23, true, 20), (24, true, 18), (25, true, 5), (26, true, 10), (27, true, 15), (28, true, 12), (29, true, 6), (30, true, 24), (31, true, 12), (32, true, 15), (33, true, 10), (34, true, 5), (35, true, 15), (36, true, 15), (37, true, 18), (38, true, 18), (39, true, 36), (40, true, 18), (41, true, 12), (42, true, 6), (43, true, 6), (44, true, 24), (45, true, 6), (46, true, 6), (47, true, 3), (48, true, 20), (49, true, 20), (50, true, 20), (51, true, 18), (52, true, 20), (53, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l9_R477J85t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
