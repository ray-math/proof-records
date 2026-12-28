import ProofLab.Erdos1011N41S10A5L5R255J101T4Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t4_sparse10)
    (cert := [(0, true, 14), (1, true, 17), (2, true, 17), (3, true, 24), (4, true, 7), (5, true, 24), (6, true, 10), (7, true, 7), (8, true, 24), (9, true, 24), (10, true, 24), (11, true, 4), (12, true, 14), (13, true, 10), (14, true, 4), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 4), (19, true, 24), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 24), (25, true, 24), (26, true, 4), (27, true, 24), (28, true, 5), (29, true, 4), (30, true, 19), (31, true, 10), (32, true, 14), (33, true, 19), (34, true, 10), (35, true, 15), (36, true, 18), (37, true, 9), (38, true, 1), (39, true, 8), (40, true, 20), (41, true, 20), (42, true, 8), (43, true, 24), (44, true, 4), (45, true, 16), (46, true, 12), (47, true, 19), (48, true, 14), (49, true, 10), (50, true, 1), (51, true, 9), (52, true, 5), (53, true, 10), (54, true, 5), (55, true, 5), (56, true, 9), (57, true, 10), (58, true, 24), (59, true, 24), (60, true, 14), (61, true, 24), (62, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t4_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
