import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse90

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf90 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse90)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 20), (5, true, 10), (6, true, 4), (7, true, 2), (8, true, 24), (9, true, 20), (10, true, 10), (11, true, 20), (12, true, 10), (13, true, 4), (14, true, 2), (15, true, 24), (16, true, 20), (17, true, 10), (18, true, 60), (19, true, 4), (20, true, 64), (21, true, 30), (22, true, 60), (23, true, 20), (24, true, 50), (25, true, 15), (27, true, 20), (30, false, 330)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse90_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

