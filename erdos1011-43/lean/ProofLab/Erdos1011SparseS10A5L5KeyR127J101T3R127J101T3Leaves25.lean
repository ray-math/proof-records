import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse25

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse25)
    (cert := [(0, true, 88), (1, true, 88), (2, true, 88), (3, true, 88), (4, true, 88), (5, true, 88), (6, true, 88), (7, true, 80), (8, true, 80), (9, true, 55), (10, true, 55), (11, true, 55), (12, true, 8), (13, true, 72), (14, true, 80), (15, true, 80), (16, true, 80), (17, true, 80), (18, true, 22), (19, true, 33), (20, true, 33), (21, true, 22), (22, true, 55), (23, true, 16), (24, true, 32), (25, true, 32), (26, true, 80), (27, true, 72), (28, true, 8), (29, true, 16), (30, true, 56), (31, true, 8), (32, true, 55), (33, true, 55), (34, true, 55), (35, true, 80), (36, true, 80), (37, true, 80), (38, true, 80), (39, true, 66), (40, true, 77), (41, true, 80), (42, true, 33), (43, true, 66), (44, true, 33), (45, true, 11), (46, true, 22), (47, true, 88), (48, true, 11), (49, true, 33), (50, true, 11), (51, true, 22), (52, true, 56), (53, true, 24), (54, true, 8), (55, true, 8), (56, true, 64), (57, true, 80), (58, true, 80), (59, true, 80), (60, true, 3), (61, true, 8), (62, true, 33), (63, true, 88), (64, true, 88), (65, true, 88), (66, true, 88), (67, true, 88), (68, false, 800), (69, true, 88), (70, true, 88), (71, true, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse25_subset r hr

