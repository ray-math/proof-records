import ProofLab.Erdos1011N41S8L5R61J37T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 6 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 6 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t6_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 4), (11, true, 2), (12, true, 2), (14, true, 24), (18, true, 4), (20, true, 4), (24, true, 2), (26, true, 2), (27, true, 2), (29, true, 2), (31, true, 2), (32, true, 2), (34, true, 4), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (41, true, 10), (45, true, 2), (46, true, 1), (47, true, 2), (48, true, 2), (49, true, 2), (51, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t6_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 6 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 6 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t6_sparse0)
    (cert := [(0, true, 24), (2, true, 24), (4, true, 24), (5, true, 8), (6, true, 24), (7, true, 24), (9, true, 18), (10, true, 18), (12, true, 8), (13, true, 8), (15, true, 24), (16, true, 18), (17, true, 18), (19, true, 16), (21, true, 16), (22, true, 6), (23, true, 12), (24, true, 18), (25, true, 6), (26, true, 6), (27, true, 12), (28, true, 18), (29, true, 6), (30, true, 6), (31, true, 24), (32, true, 6), (33, true, 8), (35, true, 8), (36, true, 16), (39, true, 16), (40, true, 16), (42, true, 24), (43, true, 5), (44, true, 4), (45, true, 3), (47, true, 24), (48, true, 16), (51, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
