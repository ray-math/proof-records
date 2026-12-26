import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse41)
    (cert := [(0, true, 60), (1, true, 60), (2, true, 60), (3, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 50), (11, true, 16), (12, true, 12), (13, true, 4), (14, true, 60), (15, true, 50), (16, true, 60), (17, true, 30), (18, true, 20), (19, true, 60), (20, true, 10), (21, true, 40), (22, true, 16), (23, true, 16), (24, true, 16), (25, true, 16), (26, true, 16), (27, true, 60), (28, true, 16), (29, true, 1290), (30, true, 110), (31, true, 110), (32, true, 110), (33, true, 16), (34, true, 12), (35, true, 4), (36, true, 16), (37, true, 16), (38, true, 10), (39, true, 60), (40, true, 40), (41, true, 30), (42, true, 60), (43, true, 20), (44, true, 50), (45, true, 60), (46, true, 16), (47, true, 16), (48, true, 16), (49, true, 16), (50, true, 220), (51, true, 16), (52, true, 220), (53, true, 110), (54, true, 220), (55, true, 60), (56, true, 50), (57, true, 4), (58, true, 12), (59, true, 16), (60, true, 8), (61, true, 8), (62, true, 16), (63, true, 16), (64, true, 16), (65, true, 39), (66, true, 60), (67, true, 60), (68, true, 60), (69, true, 60), (70, false, 16), (71, true, 60), (74, false, 1290)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse41_subset r hr

