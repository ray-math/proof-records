import ProofLab.Erdos1011N41S8L5R61J37T4Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t4_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 4 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t4_sparse5)
    (cert := [(0, true, 80), (1, true, 80), (2, true, 64), (3, true, 80), (4, true, 16), (5, true, 42), (6, true, 16), (7, true, 26), (8, true, 16), (9, true, 64), (10, true, 80), (11, true, 80), (12, true, 80), (13, true, 64), (14, true, 42), (15, true, 42), (16, true, 80), (17, true, 16), (18, true, 16), (19, true, 38), (20, true, 4), (21, true, 12), (22, true, 80), (23, true, 30), (24, true, 42), (25, true, 80), (26, true, 38), (27, true, 4), (28, true, 16), (29, true, 16), (30, true, 16), (31, true, 48), (32, true, 48), (33, true, 16), (34, true, 5), (35, true, 19), (36, true, 80), (37, true, 80), (38, true, 80), (39, true, 80), (40, true, 64), (41, true, 224), (42, true, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t4_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
