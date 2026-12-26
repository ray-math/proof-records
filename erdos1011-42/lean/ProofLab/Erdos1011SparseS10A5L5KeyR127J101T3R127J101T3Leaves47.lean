import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse47

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse47)
    (cert := [(0, true, 90), (1, true, 18), (2, true, 90), (3, true, 90), (4, true, 90), (5, true, 72), (6, true, 90), (7, true, 90), (8, true, 18), (9, true, 72), (10, true, 90), (11, true, 18), (12, true, 72), (13, true, 18), (14, true, 18), (15, true, 90), (16, true, 90), (17, true, 60), (18, true, 10), (19, true, 20), (20, true, 18), (21, true, 18), (22, true, 18), (23, true, 18), (24, true, 18), (25, true, 10), (26, true, 10), (27, true, 70), (28, true, 90), (29, true, 90), (30, true, 18), (31, true, 18), (32, true, 18), (33, true, 18), (34, true, 90), (35, true, 72), (36, true, 18), (37, true, 90), (38, true, 18), (39, true, 18), (40, true, 18), (41, true, 18), (42, true, 100), (43, true, 80), (44, true, 18), (45, true, 180), (46, true, 90), (47, true, 40), (48, true, 10), (49, true, 30), (50, true, 100), (51, true, 10), (52, true, 100), (53, true, 18), (54, true, 18), (55, true, 18), (56, true, 18), (57, true, 18), (58, true, 18), (59, true, 27), (60, true, 90), (61, true, 72), (62, true, 90), (63, true, 90), (64, true, 90), (65, true, 90), (66, false, 72), (68, true, 90), (69, true, 90), (76, true, 90), (78, false, 612)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse47_subset r hr

