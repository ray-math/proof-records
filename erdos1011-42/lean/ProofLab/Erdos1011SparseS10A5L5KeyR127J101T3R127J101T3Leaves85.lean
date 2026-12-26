import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse85

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf85 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse85)
    (cert := [(0, true, 168), (1, true, 168), (2, true, 168), (3, true, 168), (4, true, 168), (5, true, 168), (6, true, 168), (7, true, 21), (8, true, 168), (9, true, 168), (10, true, 168), (11, true, 47), (12, true, 47), (13, true, 147), (14, true, 147), (15, true, 21), (16, true, 126), (17, true, 41), (18, true, 6), (19, true, 47), (20, true, 47), (21, true, 47), (22, true, 47), (23, true, 147), (24, true, 147), (25, true, 147), (26, true, 47), (27, true, 20), (28, true, 27), (29, true, 20), (30, true, 27), (31, true, 47), (32, true, 147), (33, true, 147), (34, true, 147), (35, true, 47), (36, true, 47), (37, true, 47), (38, true, 47), (39, true, 21), (40, true, 21), (41, true, 21), (42, true, 168), (43, true, 84), (44, true, 13), (45, true, 34), (46, true, 315), (47, true, 126), (48, true, 42), (49, true, 21), (50, true, 168), (51, true, 84), (52, true, 126), (53, true, 20), (54, true, 27), (55, true, 47), (56, true, 47), (57, true, 47), (58, true, 47), (59, true, 26), (60, true, 37), (61, true, 21), (62, true, 168), (63, true, 168), (64, true, 168), (65, true, 168), (66, true, 168), (67, true, 42), (70, true, 168), (77, true, 168), (78, false, 903)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse85_subset r hr

