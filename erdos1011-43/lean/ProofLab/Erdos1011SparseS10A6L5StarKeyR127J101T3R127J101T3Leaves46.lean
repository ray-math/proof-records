import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse46

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse46)
    (cert := [(0, true, 182), (1, true, 182), (2, true, 156), (3, true, 182), (4, true, 182), (5, true, 182), (6, true, 182), (7, true, 182), (8, true, 182), (9, true, 182), (10, true, 182), (11, true, 56), (12, true, 56), (13, true, 78), (14, true, 26), (15, true, 26), (16, true, 78), (17, true, 104), (18, true, 56), (19, true, 56), (20, true, 56), (21, true, 56), (22, true, 28), (23, true, 14), (24, true, 14), (25, true, 182), (26, true, 2296), (27, true, 182), (28, true, 2478), (29, true, 182), (30, true, 56), (31, true, 104), (32, true, 104), (33, true, 52), (34, true, 52), (35, true, 56), (36, true, 56), (37, true, 56), (38, true, 56), (39, true, 238), (40, true, 104), (41, true, 104), (42, true, 104), (43, true, 56), (44, true, 56), (45, true, 56), (46, true, 56), (47, true, 238), (48, true, 156), (49, true, 130), (50, true, 56), (51, true, 130), (52, true, 78), (53, true, 78), (54, true, 26), (55, true, 78), (56, true, 78), (57, true, 130), (58, true, 26), (59, true, 56), (60, true, 56), (61, true, 238), (62, true, 56), (63, true, 56), (64, true, 42), (65, true, 126), (66, true, 70), (67, true, 56), (68, true, 238), (69, true, 238), (70, true, 13), (71, true, 56), (72, true, 22), (73, true, 182), (74, true, 2478), (75, true, 182), (76, true, 182), (77, true, 26), (78, false, 2296), (83, true, 182), (84, true, 2660)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse46_subset r hr

