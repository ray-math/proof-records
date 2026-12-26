import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse43

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse43)
    (cert := [(0, true, 27), (1, true, 60), (2, true, 60), (3, true, 33), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 54), (8, true, 60), (9, true, 60), (10, true, 60), (11, true, 50), (12, true, 6), (13, true, 3), (14, true, 3), (15, true, 60), (16, true, 30), (17, true, 20), (18, true, 60), (19, true, 50), (20, true, 60), (21, true, 10), (22, true, 40), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 110), (29, true, 110), (30, true, 110), (31, true, 6), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 30), (36, true, 60), (37, true, 20), (38, true, 10), (39, true, 60), (40, true, 40), (41, true, 50), (42, true, 60), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 220), (48, true, 6), (49, true, 220), (50, true, 110), (51, true, 220), (52, true, 60), (53, true, 50), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 49), (61, true, 60), (62, true, 60), (63, true, 60), (64, true, 60), (65, true, 60), (68, true, 60), (69, true, 60), (75, false, 1264)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse43_subset r hr

