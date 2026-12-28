import ProofLab.Erdos1011N41S10A5L5R255J229T5Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t5_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t5_sparse5)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 3), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 3), (14, true, 3), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 5), (22, true, 10), (23, true, 5), (24, true, 5), (25, true, 1), (26, true, 2), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 3), (31, true, 6), (32, true, 6), (33, true, 3), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 10), (38, true, 6), (39, true, 6), (40, true, 3), (41, true, 1), (42, true, 11), (43, true, 3), (44, true, 1), (45, true, 2), (46, true, 3), (47, true, 3), (48, true, 1), (49, true, 2), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 1), (54, true, 2), (55, true, 1), (56, true, 2), (57, true, 3), (58, true, 2), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 7), (65, true, 10), (66, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t5_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
