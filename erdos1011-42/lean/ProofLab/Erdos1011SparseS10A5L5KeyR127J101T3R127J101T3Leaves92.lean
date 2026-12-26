import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse92

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse92)
    (cert := [(0, true, 6), (1, true, 12), (2, true, 6), (3, true, 12), (4, true, 6), (5, true, 6), (6, true, 12), (7, true, 6), (8, true, 12), (9, true, 6), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 10), (16, true, 12), (17, true, 6), (18, true, 4), (19, true, 12), (20, true, 10), (21, true, 12), (22, true, 2), (23, true, 8), (24, true, 22), (25, true, 22), (26, true, 22), (27, true, 6), (28, true, 12), (29, true, 4), (30, true, 2), (31, true, 12), (32, true, 8), (33, true, 10), (34, true, 12), (35, true, 44), (36, true, 44), (37, true, 22), (38, true, 44), (39, true, 22), (40, true, 11), (41, true, 12), (42, true, 12), (43, true, 12), (44, true, 12), (45, true, 12), (51, false, 278)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse92_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

