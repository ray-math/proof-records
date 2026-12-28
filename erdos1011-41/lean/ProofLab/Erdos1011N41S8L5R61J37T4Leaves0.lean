import ProofLab.Erdos1011N41S8L5R61J37T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t4_sparse0)
    (cert := [(0, true, 5), (1, true, 7), (2, true, 2), (4, true, 5), (5, true, 7), (7, true, 7), (9, true, 7), (10, true, 7), (11, true, 2), (14, true, 2), (15, true, 7), (17, true, 7), (18, true, 75), (21, true, 2), (23, true, 2), (24, true, 14), (26, true, 14), (28, true, 2), (29, true, 4), (30, true, 5), (31, true, 7), (32, true, 2), (34, true, 7), (35, true, 1), (36, true, 3), (37, true, 5), (39, true, 14), (42, true, 7), (43, true, 7), (44, true, 7), (45, true, 7), (46, true, 28), (48, true, 1), (49, true, 6), (50, true, 7), (51, true, 7), (52, true, 7), (53, false, 75)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t4_sparse0)
    (cert := [(0, true, 42), (3, true, 42), (5, true, 42), (6, true, 42), (7, true, 42), (8, true, 26), (9, true, 42), (10, true, 28), (12, true, 16), (13, true, 16), (16, true, 42), (17, true, 28), (19, true, 42), (20, true, 376), (21, true, 16), (22, true, 16), (25, true, 70), (27, true, 70), (28, true, 16), (29, true, 34), (30, true, 10), (31, true, 42), (33, true, 16), (34, true, 10), (35, true, 8), (36, true, 42), (37, true, 26), (38, true, 42), (40, true, 14), (41, true, 14), (42, true, 42), (43, true, 28), (45, true, 70), (47, true, 140), (48, true, 8), (49, true, 27), (50, true, 42), (51, true, 42), (53, true, 42), (54, false, 376)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
