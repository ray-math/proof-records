import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse14

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse14)
    (cert := [(0, true, 154), (1, true, 154), (2, true, 110), (3, true, 154), (4, true, 154), (5, true, 44), (6, true, 154), (7, true, 154), (8, true, 70), (9, true, 28), (10, true, 98), (11, true, 99), (12, true, 99), (13, true, 99), (14, true, 14), (15, true, 28), (16, true, 56), (17, true, 98), (18, true, 98), (19, true, 98), (20, true, 98), (21, true, 99), (22, true, 99), (23, true, 99), (24, true, 98), (25, true, 56), (26, true, 42), (27, true, 84), (28, true, 14), (29, true, 98), (30, true, 99), (31, true, 55), (32, true, 44), (33, true, 55), (34, true, 44), (35, true, 42), (36, true, 56), (37, true, 98), (38, true, 98), (39, true, 98), (40, true, 55), (41, true, 44), (42, true, 154), (43, true, 98), (44, true, 154), (45, true, 11), (46, true, 22), (47, true, 66), (48, true, 11), (49, true, 33), (50, true, 154), (51, true, 11), (52, true, 88), (53, true, 44), (54, true, 98), (55, true, 98), (56, true, 98), (57, true, 98), (58, true, 98), (59, true, 22), (60, true, 21), (61, true, 34), (62, true, 154), (63, true, 154), (64, true, 154), (65, true, 154), (66, true, 154), (67, false, 980), (69, true, 154), (70, true, 154), (72, true, 154), (73, true, 154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse14_subset r hr

