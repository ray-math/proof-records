import ProofLab.Erdos1011N41S8L5R31J5T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R31J5t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R31J5t2_sparse1)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (5, true, 4), (6, true, 4), (10, true, 8), (12, true, 2), (13, true, 4), (14, true, 4), (16, true, 4), (17, true, 4), (18, true, 52), (22, true, 10), (26, true, 10), (29, true, 2), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 4), (36, true, 10), (39, true, 22), (40, true, 4), (41, true, 4), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (49, true, 5), (50, true, 1), (52, true, 4), (54, true, 4), (55, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R31J5t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R31J5t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(265, (1 : Int))], some (1 : Int), none⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(265, (1 : Int))], some (1 : Int), none⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R31J5t2_sparse1)
    (cert := [(3, true, 8), (4, true, 8), (5, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (11, true, 3), (12, true, 8), (15, true, 3), (16, true, 8), (17, true, 8), (19, true, 8), (20, true, 17), (21, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (27, true, 3), (28, true, 3), (32, true, 5), (33, true, 2), (34, true, 4), (35, true, 8), (37, true, 8), (38, true, 8), (42, true, 1), (43, true, 5), (44, true, 5), (47, true, 11), (48, true, 3), (49, true, 1), (51, true, 8), (52, true, 8), (53, false, 3), (54, true, 8), (55, true, 8), (56, false, 17), (57, false, 8), (58, false, 8), (59, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R31J5t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
