import ProofLab.Erdos1011N41S9A5L5R255J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t3_sparse2)
    (cert := [(0, true, 48), (1, true, 15), (2, true, 48), (3, true, 13), (4, true, 34), (5, true, 7), (6, true, 24), (7, true, 33), (8, true, 23), (9, true, 48), (10, true, 24), (11, true, 48), (12, true, 48), (13, true, 26), (14, true, 48), (15, true, 14), (16, true, 36), (17, true, 36), (18, true, 24), (19, true, 36), (20, true, 48), (21, true, 12), (22, true, 26), (23, true, 22), (24, true, 4), (25, true, 26), (26, true, 8), (27, true, 18), (28, true, 48), (29, true, 26), (30, true, 14), (31, true, 14), (32, true, 36), (33, true, 12), (34, true, 12), (35, true, 24), (36, true, 12), (37, true, 12), (38, true, 24), (39, true, 24), (40, true, 14), (41, true, 14), (42, true, 14), (43, true, 1), (44, true, 13), (45, true, 12), (46, true, 2), (47, true, 10), (48, true, 15), (49, true, 48), (50, true, 48), (51, true, 14), (52, true, 36), (53, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
