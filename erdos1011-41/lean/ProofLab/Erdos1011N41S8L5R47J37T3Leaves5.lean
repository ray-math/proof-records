import ProofLab.Erdos1011N41S8L5R47J37T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 3 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 3 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t3_sparse5)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 6), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 22), (11, true, 22), (12, true, 6), (13, true, 22), (14, true, 6), (15, true, 6), (16, true, 22), (17, true, 6), (18, true, 22), (19, true, 22), (20, true, 22), (21, true, 6), (22, true, 6), (23, true, 4), (24, true, 2), (25, true, 16), (26, true, 10), (27, true, 2), (28, true, 6), (29, true, 18), (30, true, 10), (31, true, 6), (32, true, 5), (33, true, 22), (34, true, 66), (35, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
