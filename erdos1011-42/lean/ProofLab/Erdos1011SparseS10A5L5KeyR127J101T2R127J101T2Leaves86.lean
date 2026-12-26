import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse86

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf86 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse86)
    (cert := [(0, true, 38), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 38), (6, true, 38), (7, true, 38), (8, true, 38), (9, true, 18), (10, true, 20), (11, true, 30), (12, true, 8), (13, true, 8), (14, true, 38), (15, true, 38), (16, true, 14), (17, true, 24), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 6), (22, true, 2), (23, true, 38), (24, true, 38), (25, true, 38), (26, true, 8), (27, true, 38), (28, true, 38), (29, true, 38), (30, true, 38), (31, true, 38), (32, true, 224), (33, true, 38), (34, true, 8), (35, true, 8), (36, true, 8), (37, true, 8), (38, true, 38), (39, true, 38), (40, true, 24), (41, true, 14), (42, true, 8), (43, true, 8), (44, true, 2), (45, true, 6), (46, true, 8), (47, true, 224), (48, true, 76), (49, true, 8), (50, true, 76), (51, true, 38), (52, true, 76), (53, true, 38), (54, true, 6), (55, true, 2), (56, true, 8), (57, true, 8), (58, true, 8), (59, true, 8), (60, true, 8), (61, true, 11), (62, true, 38), (63, true, 38), (64, true, 38), (65, true, 38), (66, true, 38), (68, true, 38), (70, true, 38), (71, true, 338), (72, false, 224)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse86_subset r hr

