import ProofLab.Erdos1011N41S8L5R61J37T5Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t5_sparse1)
    (cert := [(0, true, 4), (1, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 2), (7, true, 2), (8, true, 2), (11, true, 2), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 2), (16, true, 2), (17, true, 36), (20, true, 6), (21, true, 4), (22, true, 2), (23, true, 2), (25, true, 4), (27, true, 2), (28, true, 2), (30, true, 2), (31, true, 2), (32, true, 4), (33, true, 2), (35, true, 6), (37, true, 6), (39, true, 6), (42, true, 12), (44, true, 2), (45, true, 1), (47, true, 4), (48, true, 4), (49, true, 4), (51, true, 4), (52, true, 4), (53, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t5_sparse1)
    (cert := [(0, true, 40), (1, true, 40), (2, true, 24), (4, true, 40), (5, true, 40), (7, true, 30), (8, true, 10), (9, true, 20), (10, true, 8), (11, true, 8), (13, true, 40), (14, true, 24), (15, true, 30), (16, true, 30), (18, true, 40), (19, true, 16), (21, true, 16), (23, true, 10), (24, true, 20), (25, true, 20), (26, true, 40), (27, true, 10), (29, true, 10), (30, true, 20), (31, true, 30), (32, true, 40), (34, true, 16), (36, true, 16), (38, true, 16), (40, true, 16), (41, true, 40), (43, true, 11), (44, true, 8), (46, true, 1), (47, true, 40), (48, true, 16), (49, true, 40), (51, true, 40), (52, true, 24), (53, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
