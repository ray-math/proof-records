import ProofLab.Erdos1011N41S9A4L5R127J101T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 4 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t4_sparse3)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 5), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 10), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 10), (20, true, 8), (21, true, 6), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 4), (27, true, 8), (28, true, 5), (29, true, 4), (30, true, 8), (31, true, 4), (32, true, 8), (33, true, 2), (34, true, 2), (35, true, 4), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 5), (41, true, 2), (42, true, 3), (43, true, 5), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 24), (48, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
