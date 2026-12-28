import ProofLab.Erdos1011N41S8L5R61J37T5Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t5_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t5_sparse2)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (5, true, 6), (6, true, 6), (7, true, 4), (8, true, 2), (9, true, 2), (11, true, 6), (12, true, 4), (14, true, 6), (15, true, 6), (16, true, 50), (19, true, 2), (20, true, 2), (22, true, 10), (24, true, 10), (26, true, 2), (27, true, 4), (29, true, 2), (30, true, 6), (31, true, 2), (32, true, 2), (34, true, 6), (35, true, 4), (37, true, 10), (38, true, 6), (39, true, 4), (40, true, 2), (41, true, 6), (42, true, 2), (44, true, 20), (47, true, 2), (49, true, 3), (50, true, 6), (51, true, 6), (52, true, 12), (53, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t5_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t5_sparse2)
    (cert := [(0, true, 16), (2, true, 16), (3, true, 16), (4, true, 8), (5, true, 16), (6, true, 8), (8, true, 9), (9, true, 8), (10, true, 1), (12, true, 8), (13, true, 8), (14, true, 16), (15, true, 16), (17, true, 16), (18, true, 2), (19, true, 7), (21, true, 9), (23, true, 8), (25, true, 8), (26, true, 9), (27, true, 4), (28, true, 5), (30, true, 16), (31, true, 9), (33, true, 3), (34, true, 15), (35, true, 7), (36, true, 8), (38, true, 8), (42, true, 8), (43, true, 8), (45, true, 16), (46, true, 1), (47, true, 4), (48, true, 3), (50, true, 16), (51, true, 16), (52, true, 40), (53, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
