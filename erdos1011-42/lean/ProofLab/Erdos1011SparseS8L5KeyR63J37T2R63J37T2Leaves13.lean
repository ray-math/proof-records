import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse13

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse13)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 8), (15, true, 8), (16, true, 10), (17, true, 8), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 8), (22, true, 4), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 2), (28, true, 3), (29, true, 10), (30, true, 10), (31, true, 10), (36, true, 14), (37, true, 30), (38, true, 10), (39, true, 10), (40, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

