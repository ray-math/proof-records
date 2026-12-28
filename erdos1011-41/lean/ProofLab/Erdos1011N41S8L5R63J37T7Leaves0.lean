import ProofLab.Erdos1011N41S8L5R63J37T7Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t7_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 7 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 7 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t7_sparse0)
    (cert := [(0, true, 10), (1, true, 3), (2, true, 5), (3, true, 2), (4, true, 3), (5, true, 9), (6, true, 6), (7, true, 13), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 39), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 9), (21, true, 4), (22, true, 9), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 9), (28, true, 9), (29, true, 4), (30, true, 17), (31, true, 5), (32, true, 9), (33, true, 9), (34, true, 4), (35, true, 1), (36, true, 10), (37, true, 10), (38, true, 2), (39, true, 9), (40, true, 13), (41, true, 1), (42, true, 22), (43, true, 31), (44, true, 13), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 11), (50, true, 10), (51, true, 49), (52, true, 9), (53, true, 1), (54, false, 39), (55, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t7_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 7 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 7 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t7_sparse0)
    (cert := [(11, true, 1), (12, true, 1), (13, true, 1), (51, true, 1), (54, false, 1), (55, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
