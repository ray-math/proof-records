import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse60

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf60 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse60)
    (cert := [(0, true, 6), (1, true, 4), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 4), (10, true, 4), (11, true, 10), (12, true, 2), (13, true, 2), (14, true, 6), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 4), (25, true, 2), (26, true, 1), (28, true, 4), (29, false, 4), (30, false, 10), (31, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse60_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

