import ProofLab.Erdos1011N41S10A6L5StarR255J101T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 4 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 4 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t4_sparse2)
    (cert := [(0, true, 70), (1, true, 28), (2, true, 70), (3, true, 42), (4, true, 42), (5, true, 28), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 38), (16, true, 14), (17, true, 70), (18, true, 70), (19, true, 70), (20, true, 14), (21, true, 70), (22, true, 70), (23, true, 70), (24, true, 70), (25, true, 56), (26, true, 14), (27, true, 14), (28, true, 14), (29, true, 32), (30, true, 6), (31, true, 14), (32, true, 56), (33, true, 42), (34, true, 56), (35, true, 42), (36, true, 14), (37, true, 14), (38, true, 42), (39, true, 56), (40, true, 28), (41, true, 38), (42, true, 32), (43, true, 6), (44, true, 38), (45, true, 38), (46, true, 32), (47, true, 64), (48, true, 26), (49, true, 56), (50, true, 42), (51, true, 28), (52, true, 28), (53, true, 14), (54, true, 28), (55, true, 14), (56, true, 14), (57, true, 19), (58, true, 9), (59, true, 70), (60, true, 70), (61, true, 70), (62, true, 560)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
