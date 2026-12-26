import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse63

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf63 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse63)
    (cert := [(0, true, 18), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 12), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 10), (12, true, 18), (13, true, 6), (14, true, 12), (15, true, 40), (16, true, 30), (17, true, 10), (18, true, 30), (19, true, 10), (20, true, 18), (21, true, 12), (22, true, 6), (23, true, 18), (24, true, 18), (25, true, 30), (26, true, 251), (27, true, 180), (28, true, 30), (29, true, 18), (30, true, 221), (31, true, 40), (32, true, 40), (33, true, 18), (34, true, 18), (35, true, 18), (36, true, 18), (37, true, 30), (38, true, 10), (39, true, 30), (40, true, 10), (41, true, 30), (42, true, 10), (43, true, 18), (44, true, 18), (45, true, 12), (46, true, 6), (47, true, 18), (48, true, 80), (49, true, 18), (50, true, 10), (51, true, 70), (52, true, 19), (53, true, 21), (54, true, 80), (55, true, 30), (56, true, 10), (57, true, 18), (58, true, 18), (59, true, 18), (60, true, 18), (61, true, 6), (62, true, 12), (63, true, 18), (64, true, 2), (65, true, 30), (66, true, 12), (67, true, 30), (68, true, 30), (69, true, 30), (70, true, 30), (71, true, 30), (72, true, 251), (73, false, 180), (74, true, 30), (75, false, 261)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse63_subset r hr

