import ProofLab.Erdos1011N41S8L5R239J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 3 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 3 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J101t3_sparse2)
    (cert := [(0, true, 18), (1, true, 2), (2, true, 14), (3, true, 2), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 4), (9, true, 14), (10, true, 4), (11, true, 14), (12, true, 4), (13, true, 14), (14, true, 12), (15, true, 4), (16, true, 14), (17, true, 4), (18, true, 6), (19, true, 4), (20, true, 4), (21, true, 2), (22, true, 2), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 12), (28, true, 2), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 6), (33, true, 8), (34, true, 7), (35, true, 2), (36, true, 18), (37, true, 18), (38, true, 16), (39, true, 18), (40, true, 14), (41, true, 4), (42, true, 12), (43, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
