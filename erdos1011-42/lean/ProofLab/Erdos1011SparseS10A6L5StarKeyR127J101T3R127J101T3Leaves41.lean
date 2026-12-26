import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse41)
    (cert := [(0, true, 130), (1, true, 130), (2, true, 130), (3, true, 130), (4, true, 130), (5, true, 130), (6, true, 130), (7, true, 100), (8, true, 130), (9, true, 30), (10, true, 30), (11, true, 30), (12, true, 78), (13, true, 78), (14, true, 78), (15, true, 20), (16, true, 10), (17, true, 30), (18, true, 30), (19, true, 30), (20, true, 90), (21, true, 70), (22, true, 130), (23, true, 1230), (24, true, 1100), (25, true, 130), (26, true, 130), (27, true, 30), (28, true, 78), (29, true, 26), (30, true, 52), (31, true, 30), (32, true, 30), (33, true, 30), (34, true, 30), (35, true, 160), (36, true, 52), (37, true, 26), (38, true, 78), (39, true, 78), (40, true, 30), (41, true, 30), (42, true, 30), (43, true, 30), (44, true, 160), (45, true, 52), (46, true, 130), (47, true, 26), (48, true, 30), (49, true, 130), (50, true, 78), (51, true, 26), (52, true, 130), (53, true, 52), (54, true, 26), (55, true, 26), (56, true, 30), (57, true, 30), (58, true, 160), (59, true, 30), (60, true, 30), (61, true, 160), (62, true, 30), (63, true, 50), (64, true, 40), (65, true, 70), (66, true, 160), (67, true, 13), (68, true, 15), (69, true, 37), (70, true, 130), (71, true, 130), (72, true, 1230), (73, true, 130), (74, true, 130), (80, true, 1360), (81, false, 1100), (82, true, 260), (83, false, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse41_subset r hr

