import ProofLab.Erdos1011N41S8L5R63J37T5Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t5_sparse6)
    (cert := [(0, true, 1), (1, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (10, true, 7), (14, true, 1), (15, true, 1), (16, true, 8), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (27, true, 2), (28, true, 1), (29, true, 1), (31, true, 1), (32, true, 1), (34, true, 1), (35, true, 1), (36, true, 2), (40, true, 4), (44, true, 1), (45, true, 1), (46, true, 8), (47, true, 1), (48, false, 2), (49, true, 10), (50, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t5_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t5_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 5 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t5_sparse6)
    (cert := [(0, true, 77), (1, true, 11), (2, true, 5), (3, true, 1), (4, true, 12), (5, true, 12), (6, true, 6), (7, true, 1), (8, true, 1), (9, true, 1), (11, true, 77), (12, true, 77), (13, true, 65), (14, true, 12), (15, true, 11), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 12), (22, true, 6), (23, true, 6), (24, true, 9), (25, true, 4), (26, true, 18), (28, true, 11), (29, true, 8), (30, true, 2), (31, true, 9), (32, true, 10), (33, true, 2), (34, true, 18), (37, true, 12), (38, true, 6), (39, true, 36), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 8), (45, true, 77), (46, true, 77), (47, true, 12), (48, false, 83), (49, true, 23), (50, true, 154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t5_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
