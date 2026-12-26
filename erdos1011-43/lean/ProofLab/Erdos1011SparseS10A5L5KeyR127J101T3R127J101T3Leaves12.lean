import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse12

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse12)
    (cert := [(0, true, 171), (1, true, 171), (2, true, 171), (3, true, 171), (4, true, 171), (5, true, 171), (6, true, 171), (7, true, 19), (8, true, 32), (9, true, 32), (10, true, 32), (11, true, 32), (12, true, 32), (13, true, 83), (14, true, 139), (15, true, 32), (16, true, 32), (17, true, 32), (18, true, 32), (19, true, 222), (20, true, 95), (21, true, 32), (22, true, 95), (23, true, 95), (24, true, 32), (25, true, 8), (26, true, 24), (27, true, 107), (28, true, 115), (29, true, 32), (30, true, 32), (31, true, 222), (32, true, 32), (33, true, 222), (34, true, 222), (35, true, 32), (36, true, 32), (37, true, 32), (38, true, 32), (39, true, 222), (40, true, 95), (41, true, 32), (42, true, 57), (43, true, 38), (44, true, 95), (45, true, 32), (46, true, 32), (47, true, 222), (48, true, 32), (49, true, 32), (50, true, 43), (51, true, 40), (52, true, 139), (53, true, 32), (54, true, 222), (55, true, 222), (56, true, 95), (57, true, 32), (58, true, 95), (59, true, 95), (60, true, 32), (61, true, 32), (62, true, 222), (63, true, 32), (64, true, 32), (65, true, 222), (66, true, 32), (67, true, 222), (68, true, 222), (69, true, 32), (70, true, 76), (71, true, 76), (72, true, 76), (73, true, 38), (74, true, 19), (75, true, 32), (76, true, 107), (77, true, 48), (78, true, 67), (79, true, 114), (80, true, 171), (81, true, 76), (82, true, 76), (83, true, 76), (84, true, 57), (85, true, 32), (86, true, 222), (87, true, 222), (88, true, 32), (89, true, 222), (90, true, 222), (91, true, 222), (92, true, 32), (93, true, 63), (94, true, 171), (95, true, 171), (96, true, 139), (97, true, 171), (98, true, 171), (99, true, 171), (100, false, 2318), (102, true, 171), (103, true, 171), (105, false, 2064)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse12_subset r hr

