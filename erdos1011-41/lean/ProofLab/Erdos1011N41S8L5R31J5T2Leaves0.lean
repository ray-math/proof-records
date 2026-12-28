import ProofLab.Erdos1011N41S8L5R31J5T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R31J5t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R31J5t2_sparse0)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (7, true, 2), (9, true, 2), (10, true, 4), (13, true, 2), (14, true, 2), (15, true, 2), (19, true, 32), (23, true, 6), (28, true, 6), (32, true, 6), (33, true, 2), (34, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (42, true, 12), (45, true, 2), (46, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (54, true, 3), (56, true, 2), (57, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R31J5t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R31J5t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R31J5t2_sparse0)
    (cert := [(1, true, 2), (3, true, 3), (5, true, 3), (6, true, 3), (8, true, 3), (9, true, 3), (10, true, 7), (11, true, 3), (12, true, 1), (16, true, 1), (17, true, 3), (18, true, 8), (20, true, 3), (21, true, 25), (22, true, 4), (24, true, 1), (25, true, 3), (26, true, 4), (27, true, 4), (29, true, 1), (30, true, 3), (31, true, 4), (35, true, 14), (40, true, 3), (41, true, 1), (43, true, 3), (44, true, 3), (45, true, 1), (47, true, 2), (48, true, 11), (50, true, 7), (51, true, 7), (53, true, 4), (55, true, 1), (56, true, 3), (57, true, 3), (58, false, 12), (59, false, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R31J5t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
