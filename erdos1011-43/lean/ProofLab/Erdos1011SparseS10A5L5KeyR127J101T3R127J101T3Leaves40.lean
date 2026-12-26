import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse40

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse40)
    (cert := [(0, true, 6), (1, true, 12), (2, true, 12), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 12), (7, true, 6), (8, true, 12), (9, true, 6), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 10), (15, true, 10), (16, true, 12), (17, true, 2), (18, true, 12), (19, true, 8), (20, true, 6), (21, true, 12), (22, true, 4), (23, true, 2), (24, true, 12), (25, true, 8), (26, true, 10), (27, true, 12), (28, true, 6), (29, true, 12), (30, true, 4), (31, true, 22), (32, true, 22), (33, true, 22), (34, true, 44), (35, true, 44), (36, true, 22), (37, true, 44), (38, true, 22), (39, true, 11), (40, true, 12), (41, true, 12), (42, true, 12), (43, false, 10), (45, true, 12), (46, true, 12), (49, false, 232)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse40_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

