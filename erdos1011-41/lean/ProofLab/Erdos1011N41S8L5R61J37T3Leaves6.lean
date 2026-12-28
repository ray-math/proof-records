import ProofLab.Erdos1011N41S8L5R61J37T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse6)
    (cert := [(0, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (8, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 21), (26, true, 2), (27, true, 2), (30, true, 4), (32, true, 2), (35, true, 4), (37, true, 2), (38, true, 1), (40, true, 1), (43, true, 1), (44, true, 1), (46, true, 4), (47, true, 1), (48, true, 1), (49, true, 1), (52, true, 1), (53, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse6)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 6), (4, true, 6), (5, true, 4), (7, true, 6), (8, true, 4), (9, true, 4), (11, true, 6), (12, true, 10), (14, true, 50), (15, true, 6), (16, true, 4), (17, true, 32), (19, true, 10), (20, true, 4), (21, true, 6), (23, true, 24), (24, true, 44), (25, true, 10), (27, true, 10), (28, true, 2), (29, true, 2), (30, true, 16), (31, true, 10), (33, true, 2), (34, true, 18), (36, true, 10), (38, true, 6), (39, true, 4), (41, true, 6), (42, true, 2), (43, true, 2), (45, true, 20), (47, true, 5), (48, true, 6), (49, true, 6), (50, true, 6), (52, true, 50), (53, true, 24), (54, false, 44), (55, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
