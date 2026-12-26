import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse42

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse42)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 2), (10, true, 8), (11, true, 10), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 6), (16, true, 4), (17, true, 10), (18, true, 4), (19, true, 6), (20, true, 10), (21, true, 8), (22, true, 16), (23, true, 2), (24, true, 16), (25, true, 312), (26, true, 50), (27, true, 16), (28, true, 16), (29, true, 246), (30, true, 10), (31, true, 8), (32, true, 8), (33, true, 16), (34, true, 8), (35, true, 16), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 26), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (48, true, 26), (49, true, 16), (50, true, 8), (51, true, 10), (52, true, 8), (53, true, 16), (54, true, 8), (55, true, 16), (56, true, 10), (57, true, 10), (58, true, 26), (59, true, 10), (60, true, 10), (61, true, 26), (62, true, 10), (63, true, 26), (64, true, 26), (65, true, 5), (66, true, 3), (67, true, 16), (68, true, 16), (69, true, 66), (70, true, 262), (76, true, 328), (77, false, 50), (78, true, 32), (79, true, 32), (82, false, 246)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse42_subset r hr

