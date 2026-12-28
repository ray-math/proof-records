import ProofLab.Erdos1011N41S8L5R111J37T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t3_sparse5)
    (cert := [(0, true, 163), (1, true, 152), (2, true, 158), (3, true, 163), (4, true, 162), (5, true, 81), (6, true, 153), (7, true, 4), (8, true, 81), (9, true, 9), (10, true, 1), (11, true, 9), (12, true, 1), (13, true, 81), (14, true, 162), (15, true, 3), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 81), (22, true, 9), (23, true, 81), (24, true, 1), (25, true, 81), (26, true, 81), (27, true, 81), (28, true, 9), (29, true, 9), (30, true, 1), (31, true, 9), (32, true, 135), (33, true, 36), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 9), (38, true, 1), (39, true, 63), (40, true, 108), (41, true, 81), (42, true, 1), (43, true, 79), (44, true, 82), (45, true, 82), (46, true, 162), (47, true, 1), (48, true, 4), (49, true, 18), (50, true, 68), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (55, true, 90), (56, true, 9), (57, true, 72), (58, true, 11), (59, true, 154), (60, true, 162), (61, true, 1), (62, true, 165)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
