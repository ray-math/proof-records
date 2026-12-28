import ProofLab.Erdos1011N41S8L5R237J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R237J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 101 2 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 101 2 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R237J101t2_sparse0)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (6, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 2), (19, true, 1), (20, true, 1), (21, true, 2), (22, true, 1), (32, true, 1), (33, true, 1), (37, true, 2), (40, true, 1), (41, true, 1), (42, true, 1), (47, true, 1), (48, true, 1), (52, false, 5)])
    (bcert := [(110, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R237J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R237J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 101 2 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 101 2 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R237J101t2_sparse0)
    (cert := [(0, true, 8), (2, true, 6), (5, true, 6), (7, true, 6), (8, true, 32), (9, true, 6), (13, true, 6), (14, true, 6), (16, true, 6), (17, true, 2), (18, true, 6), (20, true, 6), (21, true, 6), (23, true, 14), (24, true, 8), (25, true, 8), (26, true, 2), (27, true, 6), (28, true, 4), (29, true, 4), (30, true, 8), (31, true, 8), (34, true, 6), (35, true, 8), (36, true, 8), (38, true, 6), (39, true, 6), (42, true, 3), (43, true, 14), (44, true, 14), (45, true, 14), (46, true, 14), (47, true, 14), (48, true, 6), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 18), (53, false, 32)])
    (bcert := [(1126, false, 8), (1134, false, 8), (1158, false, 8), (1190, false, 8), (1222, false, 8), (1254, false, 8), (1262, false, 8), (1286, false, 8), (1318, false, 8), (1350, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R237J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
