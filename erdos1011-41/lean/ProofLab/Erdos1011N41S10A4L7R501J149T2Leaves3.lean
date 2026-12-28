import ProofLab.Erdos1011N41S10A4L7R501J149T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R501J149t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R501J149t2_sparse3)
    (cert := [(0, true, 8), (1, true, 6), (2, true, 12), (3, true, 6), (4, true, 8), (5, true, 6), (6, true, 12), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 2), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 2), (17, true, 4), (18, true, 6), (19, true, 6), (20, true, 8), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 6), (32, true, 6), (33, true, 6), (34, true, 4), (35, true, 2), (36, true, 6), (37, true, 6), (38, true, 12), (39, true, 3), (40, true, 8), (41, true, 2), (42, true, 8), (43, true, 8), (44, true, 6), (45, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R501J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
