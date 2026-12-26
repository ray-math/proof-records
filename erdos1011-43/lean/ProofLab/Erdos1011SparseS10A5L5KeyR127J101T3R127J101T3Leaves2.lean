import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse2)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 11), (8, true, 11), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 32), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 32), (20, true, 11), (21, true, 10), (22, true, 11), (23, true, 11), (24, true, 10), (25, true, 10), (26, true, 32), (27, true, 10), (28, true, 10), (29, true, 32), (30, true, 10), (31, true, 32), (32, true, 32), (33, true, 10), (34, true, 4), (35, true, 6), (36, true, 10), (37, true, 10), (38, true, 32), (39, true, 11), (40, true, 4), (41, true, 6), (42, true, 11), (43, true, 11), (44, true, 10), (45, true, 10), (46, true, 32), (47, true, 10), (48, true, 10), (49, true, 8), (50, true, 12), (51, true, 12), (52, true, 10), (53, true, 32), (54, true, 32), (55, true, 11), (56, true, 10), (57, true, 11), (58, true, 11), (59, true, 10), (60, true, 10), (61, true, 32), (62, true, 10), (63, true, 10), (64, true, 32), (65, true, 10), (66, true, 32), (67, true, 32), (68, true, 10), (69, true, 11), (70, true, 22), (71, true, 10), (72, true, 12), (73, true, 18), (74, true, 2), (75, true, 22), (76, true, 11), (77, true, 22), (78, true, 11), (79, true, 10), (80, true, 32), (81, true, 32), (82, true, 10), (83, true, 32), (84, true, 32), (85, true, 32), (86, true, 10), (87, true, 1), (88, true, 22), (89, true, 22), (90, true, 12), (91, true, 22), (92, true, 22), (93, true, 22), (94, false, 272), (96, false, 325), (98, true, 22), (99, false, 73), (100, false, 188)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse2_subset r hr

