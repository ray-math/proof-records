import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse29

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse29)
    (cert := [(0, true, 72), (1, true, 72), (2, true, 69), (3, true, 72), (4, true, 72), (5, true, 72), (6, true, 72), (7, true, 72), (8, true, 54), (9, true, 54), (10, true, 108), (11, true, 72), (12, true, 72), (13, true, 72), (14, true, 72), (15, true, 72), (16, true, 72), (17, true, 3), (18, true, 3), (19, true, 72), (20, true, 72), (21, true, 72), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 66), (27, true, 9), (28, true, 36), (29, true, 36), (30, true, 549), (31, true, 3), (32, true, 72), (33, true, 72), (34, true, 72), (35, true, 287), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 75), (41, true, 72), (42, true, 18), (43, true, 54), (44, true, 72), (45, true, 359), (46, true, 359), (47, true, 72), (48, true, 323), (49, true, 72), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 75), (55, true, 1), (56, true, 143), (57, true, 3), (58, true, 144), (59, true, 72), (60, true, 144), (61, true, 1), (62, true, 71), (63, true, 3), (64, true, 3), (65, true, 66), (66, true, 9), (67, true, 3), (68, true, 3), (69, true, 75), (70, true, 3), (71, true, 75), (72, true, 75), (73, true, 3), (74, true, 33), (75, true, 72), (76, true, 72), (77, true, 72), (80, false, 36), (81, false, 36), (84, false, 549), (85, false, 287), (87, true, 1185)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse29_subset r hr

