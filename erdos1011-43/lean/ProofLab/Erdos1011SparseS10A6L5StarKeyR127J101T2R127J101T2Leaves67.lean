import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse67

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf67 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse67)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 7), (4, true, 2), (5, true, 7), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 2), (14, true, 1), (15, true, 1), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 17), (20, true, 2), (21, true, 2), (22, true, 1), (23, true, 1), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 19), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 5), (33, true, 2), (34, true, 2), (35, true, 4), (36, true, 3), (37, true, 1), (38, true, 2), (39, true, 1), (40, true, 3), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 1), (47, true, 19), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (53, false, 17), (55, true, 4), (56, true, 27), (57, false, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse67_subset r hr

