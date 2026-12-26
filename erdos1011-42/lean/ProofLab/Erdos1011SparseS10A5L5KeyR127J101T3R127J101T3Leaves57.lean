import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse57

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf57 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse57)
    (cert := [(0, true, 21), (1, true, 60), (2, true, 60), (3, true, 39), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 54), (11, true, 54), (12, true, 50), (13, true, 6), (14, true, 6), (15, true, 110), (16, true, 110), (17, true, 110), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 60), (24, true, 10), (25, true, 40), (26, true, 60), (27, true, 30), (28, true, 20), (29, true, 60), (30, true, 50), (31, true, 3), (32, true, 3), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 60), (37, true, 50), (38, true, 60), (39, true, 30), (40, true, 20), (41, true, 60), (42, true, 10), (43, true, 40), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 220), (49, true, 6), (50, true, 220), (51, true, 110), (52, true, 220), (53, true, 110), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 49), (61, true, 60), (62, true, 60), (63, true, 6), (64, true, 60), (65, true, 60), (66, false, 50), (67, true, 60), (72, false, 1214)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse57_subset r hr

