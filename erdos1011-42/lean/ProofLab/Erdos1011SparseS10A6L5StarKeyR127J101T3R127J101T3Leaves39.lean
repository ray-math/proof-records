import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse39

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse39)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 16), (12, true, 4), (13, true, 6), (14, true, 10), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 4), (19, true, 6), (20, true, 6), (21, true, 4), (22, true, 10), (23, true, 10), (24, true, 12), (25, true, 8), (26, true, 6), (27, true, 16), (28, true, 360), (29, true, 236), (30, true, 108), (31, true, 10), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 26), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 26), (48, true, 8), (49, true, 8), (50, true, 8), (51, true, 10), (52, true, 16), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 10), (58, true, 10), (59, true, 26), (60, true, 10), (61, true, 10), (62, true, 26), (63, true, 10), (64, true, 26), (65, true, 26), (66, true, 5), (67, true, 3), (68, true, 16), (69, true, 252), (70, true, 124), (71, true, 16), (77, true, 376), (78, false, 236), (80, false, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse39_subset r hr

