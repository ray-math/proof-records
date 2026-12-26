import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse0)
    (cert := [(0, true, 20), (1, true, 30), (2, true, 20), (3, true, 10), (4, true, 20), (5, true, 10), (6, true, 4), (7, true, 2), (8, true, 24), (9, true, 330), (10, true, 30), (11, true, 30), (12, true, 30), (13, true, 10), (14, true, 20), (15, true, 10), (16, true, 20), (17, true, 2), (18, true, 4), (19, true, 24), (20, true, 60), (21, true, 60), (22, true, 20), (23, true, 50), (24, true, 4), (25, true, 64), (26, true, 30), (27, true, 15), (31, false, 330)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

