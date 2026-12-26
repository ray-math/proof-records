import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse44

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse44)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 8), (10, true, 8), (11, true, 13), (12, true, 13), (13, true, 13), (14, true, 6), (15, true, 2), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 26), (21, true, 26), (22, true, 26), (23, true, 250), (24, true, 224), (25, true, 26), (26, true, 26), (27, true, 26), (28, true, 52), (29, true, 8), (30, true, 13), (31, true, 13), (32, true, 26), (33, true, 13), (34, true, 8), (35, true, 8), (36, true, 6), (37, true, 2), (38, true, 8), (39, true, 34), (40, true, 13), (41, true, 13), (42, true, 13), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 34), (48, true, 26), (49, true, 13), (50, true, 8), (51, true, 13), (52, true, 13), (53, true, 13), (54, true, 13), (55, true, 13), (56, true, 13), (57, true, 8), (58, true, 8), (59, true, 34), (60, true, 8), (61, true, 8), (62, true, 34), (63, true, 8), (64, true, 6), (65, true, 2), (66, true, 26), (67, true, 34), (68, true, 4), (69, true, 9), (70, true, 26), (71, true, 26), (72, true, 250), (73, true, 26), (77, false, 26), (79, true, 276), (80, false, 224), (81, true, 52), (82, true, 26), (84, true, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse44_subset r hr

