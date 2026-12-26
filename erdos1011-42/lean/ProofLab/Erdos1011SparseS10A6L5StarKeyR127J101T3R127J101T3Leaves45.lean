import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse45

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse45)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 2), (8, true, 26), (9, true, 24), (10, true, 8), (11, true, 8), (12, true, 13), (13, true, 13), (14, true, 13), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 14), (20, true, 18), (21, true, 2), (22, true, 26), (23, true, 26), (24, true, 250), (25, true, 26), (26, true, 13), (27, true, 224), (28, true, 8), (29, true, 13), (30, true, 13), (31, true, 26), (32, true, 52), (33, true, 26), (34, true, 8), (35, true, 8), (36, true, 8), (37, true, 8), (38, true, 34), (39, true, 13), (40, true, 13), (41, true, 13), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 34), (47, true, 26), (48, true, 13), (49, true, 8), (50, true, 13), (51, true, 26), (52, true, 26), (53, true, 13), (54, true, 8), (55, true, 8), (56, true, 34), (57, true, 8), (58, true, 8), (59, true, 34), (60, true, 8), (61, true, 10), (62, true, 12), (63, true, 12), (64, true, 34), (65, true, 8), (66, true, 5), (67, true, 26), (68, true, 26), (69, true, 26), (70, true, 250), (71, true, 26), (75, false, 26), (77, true, 276), (78, false, 224), (80, true, 91), (81, true, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse45_subset r hr

