import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse82

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf82 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse82)
    (cert := [(0, true, 27), (1, true, 60), (2, true, 21), (3, true, 33), (4, true, 27), (5, true, 15), (6, true, 60), (7, true, 33), (8, true, 39), (9, true, 60), (10, true, 21), (11, true, 60), (12, true, 60), (13, true, 60), (14, true, 54), (15, true, 50), (16, true, 6), (17, true, 6), (18, true, 50), (19, true, 60), (20, true, 30), (21, true, 60), (22, true, 20), (23, true, 10), (24, true, 60), (25, true, 40), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 10), (32, true, 60), (33, true, 40), (34, true, 30), (35, true, 60), (36, true, 20), (37, true, 50), (38, true, 60), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 110), (44, true, 110), (45, true, 110), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 220), (51, true, 6), (52, true, 220), (53, true, 110), (54, true, 220), (55, true, 110), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 49), (63, true, 24), (64, true, 60), (65, true, 60), (66, true, 60), (67, true, 60), (68, true, 60), (71, true, 60), (76, false, 1324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse82_subset r hr

