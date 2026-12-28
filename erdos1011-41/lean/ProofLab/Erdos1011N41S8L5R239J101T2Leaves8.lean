import ProofLab.Erdos1011N41S8L5R239J101T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t2_sparse8)
    (cert := [(0, true, 29), (1, true, 9), (2, true, 4), (3, true, 27), (4, true, 24), (5, true, 20), (6, true, 24), (7, true, 2), (8, true, 3), (9, true, 2), (10, true, 24), (11, true, 3), (12, true, 24), (13, true, 24), (14, true, 24), (15, true, 2), (16, true, 3), (17, true, 24), (18, true, 5), (19, true, 24), (20, true, 2), (21, true, 17), (22, true, 5), (23, true, 3), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 3), (28, true, 3), (29, true, 5), (30, true, 5), (31, true, 5), (32, true, 3), (33, true, 3), (34, true, 11), (35, true, 13), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 3), (40, true, 4), (41, true, 1), (42, true, 19), (43, true, 12), (44, true, 5), (45, true, 29), (46, true, 29), (47, true, 29), (48, true, 29), (49, true, 24), (50, true, 3), (51, true, 2), (53, true, 24), (54, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
