import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse19

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse19)
    (cert := [(0, true, 12), (1, true, 60), (2, true, 60), (3, true, 48), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 54), (8, true, 60), (9, true, 60), (10, true, 45), (11, true, 60), (12, true, 50), (13, true, 6), (14, true, 6), (15, true, 110), (16, true, 110), (17, true, 110), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 3), (23, true, 3), (24, true, 60), (25, true, 50), (26, true, 60), (27, true, 10), (28, true, 40), (29, true, 60), (30, true, 30), (31, true, 20), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 60), (37, true, 10), (38, true, 40), (39, true, 60), (40, true, 50), (41, true, 60), (42, true, 30), (43, true, 20), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 220), (49, true, 6), (50, true, 220), (51, true, 110), (52, true, 220), (53, true, 110), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 49), (61, true, 60), (62, true, 60), (63, true, 15), (64, true, 60), (66, true, 60), (67, true, 60), (68, false, 50), (69, false, 1214)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse19_subset r hr

