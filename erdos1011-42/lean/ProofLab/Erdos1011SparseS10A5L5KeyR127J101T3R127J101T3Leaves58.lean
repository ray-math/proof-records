import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse58

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf58 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse58)
    (cert := [(0, true, 18), (1, true, 60), (2, true, 42), (3, true, 54), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 51), (11, true, 60), (12, true, 50), (13, true, 6), (14, true, 6), (15, true, 30), (16, true, 60), (17, true, 20), (18, true, 50), (19, true, 60), (20, true, 10), (21, true, 60), (22, true, 40), (23, true, 6), (24, true, 3), (25, true, 3), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 30), (30, true, 60), (31, true, 20), (32, true, 10), (33, true, 60), (34, true, 40), (35, true, 50), (36, true, 60), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 110), (42, true, 110), (43, true, 110), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 220), (49, true, 6), (50, true, 220), (51, true, 110), (52, true, 220), (53, true, 60), (54, true, 50), (55, true, 3), (56, true, 3), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 49), (63, true, 60), (64, true, 60), (65, true, 9), (66, true, 60), (67, true, 60), (69, true, 60), (75, false, 1264)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse58_subset r hr

