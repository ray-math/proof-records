import ProofLab.Erdos1011N41S8L5R61J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse0)
    (cert := [(0, true, 6), (2, true, 18), (3, true, 6), (4, true, 42), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 4), (11, true, 4), (12, true, 6), (13, true, 6), (14, true, 2), (15, true, 2), (16, true, 6), (17, true, 4), (18, true, 68), (21, true, 36), (22, true, 10), (23, true, 10), (26, true, 10), (27, true, 10), (30, true, 20), (32, true, 6), (33, true, 4), (34, true, 14), (35, true, 4), (36, true, 2), (37, true, 10), (39, true, 6), (40, true, 4), (41, true, 2), (42, true, 6), (43, true, 2), (45, true, 20), (48, true, 5), (51, true, 6), (52, true, 6), (53, true, 6), (54, false, 46), (55, false, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (5, true, 8), (6, true, 6), (7, true, 8), (9, true, 8), (10, true, 6), (11, true, 6), (12, true, 8), (13, true, 8), (14, true, 2), (15, true, 4), (16, true, 2), (19, true, 8), (20, true, 76), (22, true, 14), (24, true, 2), (25, true, 2), (27, true, 8), (28, true, 6), (29, true, 28), (31, true, 4), (32, true, 8), (33, true, 2), (34, true, 28), (38, true, 2), (39, true, 2), (42, true, 2), (44, true, 4), (46, true, 8), (47, true, 4), (49, true, 2), (50, true, 5), (51, true, 8), (52, true, 8), (53, true, 8), (54, false, 14), (55, true, 8), (56, false, 76)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
