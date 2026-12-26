import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse33

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse33)
    (cert := [(0, true, 154), (1, true, 154), (2, true, 110), (3, true, 154), (4, true, 154), (5, true, 44), (6, true, 154), (7, true, 154), (8, true, 98), (9, true, 98), (10, true, 99), (11, true, 99), (12, true, 99), (13, true, 98), (14, true, 56), (15, true, 42), (16, true, 98), (17, true, 98), (18, true, 56), (19, true, 42), (20, true, 99), (21, true, 99), (22, true, 99), (23, true, 98), (24, true, 98), (25, true, 98), (26, true, 98), (27, true, 99), (28, true, 55), (29, true, 44), (30, true, 55), (31, true, 44), (32, true, 98), (33, true, 84), (34, true, 14), (35, true, 98), (36, true, 42), (37, true, 56), (38, true, 55), (39, true, 44), (40, true, 154), (41, true, 70), (42, true, 28), (43, true, 154), (44, true, 11), (45, true, 22), (46, true, 66), (47, true, 11), (48, true, 33), (49, true, 154), (50, true, 11), (51, true, 88), (52, true, 44), (53, true, 98), (54, true, 98), (55, true, 98), (56, true, 84), (57, true, 14), (58, true, 98), (59, true, 22), (60, true, 21), (61, true, 34), (62, true, 154), (63, true, 154), (64, true, 154), (65, true, 154), (66, true, 154), (67, true, 154), (70, false, 980), (71, true, 154), (72, true, 154), (73, true, 154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse33_subset r hr

