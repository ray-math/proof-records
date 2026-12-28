import ProofLab.Erdos1011N41S9A4L5R127J101T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 3 ++ [⟨[(270, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t3_sparse8)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 154), (3, true, 84), (4, true, 84), (5, true, 84), (6, true, 84), (7, true, 70), (8, true, 47), (9, true, 42), (10, true, 42), (11, true, 42), (12, true, 47), (13, true, 154), (14, true, 112), (15, true, 70), (16, true, 112), (17, true, 154), (18, true, 47), (19, true, 7), (20, true, 40), (21, true, 3), (22, true, 44), (23, true, 42), (24, true, 42), (25, true, 42), (26, true, 37), (27, true, 10), (28, true, 47), (29, true, 47), (30, true, 27), (31, true, 20), (32, true, 112), (33, true, 14), (34, true, 47), (35, true, 28), (36, true, 98), (37, true, 84), (38, true, 42), (39, true, 42), (40, true, 42), (41, true, 84), (42, true, 47), (43, true, 34), (44, true, 13), (45, true, 30), (46, true, 17), (47, true, 47), (48, true, 47), (49, true, 5), (50, true, 37), (51, true, 84), (52, true, 84), (53, true, 84), (54, true, 37), (55, true, 602)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
