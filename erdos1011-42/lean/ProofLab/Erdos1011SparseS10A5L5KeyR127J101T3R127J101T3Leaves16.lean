import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse16

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse16)
    (cert := [(0, true, 88), (1, true, 88), (2, true, 88), (3, true, 88), (4, true, 88), (5, true, 88), (6, true, 88), (7, true, 40), (8, true, 24), (9, true, 64), (10, true, 55), (11, true, 55), (12, true, 55), (13, true, 64), (14, true, 64), (15, true, 64), (16, true, 64), (17, true, 48), (18, true, 16), (19, true, 55), (20, true, 44), (21, true, 11), (22, true, 55), (23, true, 64), (24, true, 24), (25, true, 32), (26, true, 8), (27, true, 64), (28, true, 64), (29, true, 55), (30, true, 55), (31, true, 55), (32, true, 24), (33, true, 40), (34, true, 64), (35, true, 64), (36, true, 64), (37, true, 33), (38, true, 33), (39, true, 33), (40, true, 22), (41, true, 22), (42, true, 48), (43, true, 16), (44, true, 44), (45, true, 11), (46, true, 88), (47, true, 22), (48, true, 33), (49, true, 33), (50, true, 11), (51, true, 66), (52, true, 22), (53, true, 64), (54, true, 8), (55, true, 56), (56, true, 64), (57, true, 64), (58, true, 64), (59, true, 11), (60, true, 20), (61, true, 13), (62, true, 88), (63, true, 88), (64, true, 88), (65, true, 88), (66, true, 88), (67, false, 640), (69, true, 88), (70, true, 88), (71, true, 88), (72, true, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse16_subset r hr

