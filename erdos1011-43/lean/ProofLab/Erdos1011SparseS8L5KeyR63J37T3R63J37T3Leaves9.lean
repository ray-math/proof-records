import ProofLab.Erdos1011SparseS8L5KeyR63J37T3R63J37T3Sparse9

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse9)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 10), (9, true, 10), (10, true, 2), (11, true, 10), (12, true, 2), (13, true, 2), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 8), (19, true, 8), (20, true, 4), (21, true, 8), (22, true, 4), (23, true, 8), (24, true, 4), (25, true, 4), (26, true, 10), (27, true, 2), (28, true, 3), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 20), (33, true, 10), (35, true, 10), (36, true, 4), (37, true, 10), (38, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

