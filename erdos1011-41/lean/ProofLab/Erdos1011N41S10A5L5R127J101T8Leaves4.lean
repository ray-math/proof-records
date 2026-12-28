import ProofLab.Erdos1011N41S10A5L5R127J101T8Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t8_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 8 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t8_sparse4)
    (cert := [(0, true, 63), (1, true, 63), (2, true, 63), (3, true, 63), (4, true, 63), (5, true, 63), (6, true, 63), (7, true, 7), (8, true, 36), (9, true, 9), (10, true, 27), (11, true, 14), (12, true, 21), (13, true, 35), (14, true, 35), (15, true, 9), (16, true, 27), (17, true, 18), (18, true, 18), (19, true, 36), (20, true, 27), (21, true, 9), (22, true, 63), (23, true, 63), (24, true, 63), (25, true, 27), (26, true, 9), (27, true, 35), (28, true, 35), (29, true, 28), (30, true, 7), (31, true, 36), (32, true, 36), (33, true, 27), (34, true, 9), (35, true, 36), (36, true, 7), (37, true, 28), (38, true, 35), (39, true, 35), (40, true, 36), (41, true, 36), (42, true, 27), (43, true, 9), (44, true, 18), (45, true, 18), (46, true, 63), (47, true, 42), (48, true, 36), (49, true, 28), (50, true, 28), (51, true, 28), (52, true, 21), (53, true, 63), (54, true, 42), (55, true, 36), (56, true, 36), (57, true, 36), (58, true, 36), (59, true, 18), (60, true, 18), (61, true, 18), (62, true, 17), (63, true, 63), (64, true, 63), (65, true, 63), (66, true, 63), (67, true, 189)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t8_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
