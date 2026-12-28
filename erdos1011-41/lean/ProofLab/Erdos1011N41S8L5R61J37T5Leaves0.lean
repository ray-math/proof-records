import ProofLab.Erdos1011N41S8L5R61J37T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t5_sparse0)
    (cert := [(0, true, 7), (2, true, 7), (3, true, 2), (4, true, 5), (5, true, 7), (7, true, 7), (9, true, 7), (10, true, 7), (12, true, 2), (13, true, 2), (15, true, 7), (16, true, 7), (17, true, 75), (20, true, 2), (21, true, 2), (22, true, 14), (24, true, 14), (26, true, 2), (27, true, 6), (28, true, 3), (29, true, 7), (31, true, 2), (32, true, 3), (33, true, 1), (34, true, 7), (35, true, 5), (37, true, 14), (40, true, 7), (42, true, 7), (43, true, 7), (44, true, 7), (45, true, 28), (47, true, 2), (48, true, 5), (49, true, 7), (50, true, 7), (51, true, 5), (53, false, 75)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t5_sparse0)
    (cert := [(0, true, 42), (1, true, 42), (6, true, 42), (7, true, 42), (8, true, 26), (9, true, 42), (10, true, 28), (11, true, 16), (13, true, 8), (14, true, 8), (15, true, 28), (16, true, 42), (18, true, 42), (19, true, 376), (20, true, 16), (21, true, 16), (23, true, 70), (25, true, 70), (26, true, 16), (27, true, 18), (28, true, 26), (29, true, 42), (30, true, 16), (32, true, 18), (34, true, 26), (35, true, 42), (36, true, 14), (38, true, 14), (39, true, 42), (40, true, 42), (41, true, 28), (43, true, 70), (46, true, 140), (47, true, 16), (48, true, 19), (49, true, 42), (50, true, 42), (51, true, 42), (53, true, 42), (54, false, 376)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
