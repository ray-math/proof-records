import ProofLab.Erdos1011N41S8L5R31J5T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R31J5t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(261, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(261, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R31J5t2_sparse5)
    (cert := [(2, true, 10), (3, true, 10), (5, true, 2), (7, true, 10), (9, true, 10), (10, true, 8), (12, true, 4), (16, true, 2), (17, true, 2), (24, true, 10), (25, true, 10), (26, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 2), (34, true, 2), (36, true, 2), (40, true, 2), (41, true, 2), (43, true, 2), (45, true, 4), (47, true, 8), (50, true, 10), (52, true, 2), (54, true, 2), (55, true, 8), (57, true, 8), (58, true, 4), (61, true, 2), (62, true, 3), (63, true, 10), (66, false, 2), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R31J5t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R31J5t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R31J5t2_sparse5)
    (cert := [(0, true, 40), (1, true, 28), (2, true, 35), (4, true, 40), (6, true, 35), (8, true, 35), (9, true, 35), (11, true, 13), (13, true, 29), (14, true, 5), (15, true, 5), (16, true, 7), (17, true, 7), (18, true, 5), (19, true, 40), (20, true, 40), (21, true, 40), (22, true, 35), (23, true, 120), (27, true, 5), (33, true, 7), (34, true, 7), (35, true, 5), (37, true, 5), (38, true, 2), (39, true, 7), (41, true, 7), (42, true, 5), (44, true, 7), (46, true, 71), (48, true, 7), (49, true, 35), (50, true, 22), (51, true, 28), (52, true, 8), (53, true, 35), (56, true, 5), (59, true, 38), (60, true, 33), (61, true, 7), (62, true, 25), (63, true, 35), (64, true, 5), (65, true, 35), (66, true, 113), (67, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R31J5t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
