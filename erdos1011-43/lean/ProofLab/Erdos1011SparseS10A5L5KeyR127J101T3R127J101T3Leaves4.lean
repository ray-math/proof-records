import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse4)
    (cert := [(0, true, 171), (1, true, 171), (2, true, 76), (3, true, 95), (4, true, 95), (5, true, 76), (6, true, 171), (7, true, 95), (8, true, 76), (9, true, 76), (10, true, 95), (11, true, 19), (12, true, 32), (13, true, 32), (14, true, 32), (15, true, 32), (16, true, 32), (17, true, 222), (18, true, 32), (19, true, 32), (20, true, 32), (21, true, 32), (22, true, 222), (23, true, 76), (24, true, 19), (25, true, 32), (26, true, 95), (27, true, 95), (28, true, 32), (29, true, 32), (30, true, 222), (31, true, 32), (32, true, 32), (33, true, 222), (34, true, 32), (35, true, 222), (36, true, 222), (37, true, 32), (38, true, 32), (39, true, 32), (40, true, 24), (41, true, 8), (42, true, 107), (43, true, 115), (44, true, 95), (45, true, 32), (46, true, 19), (47, true, 76), (48, true, 95), (49, true, 32), (50, true, 32), (51, true, 222), (52, true, 32), (53, true, 32), (54, true, 88), (55, true, 11), (56, true, 107), (57, true, 16), (58, true, 32), (59, true, 222), (60, true, 222), (61, true, 95), (62, true, 32), (63, true, 76), (64, true, 19), (65, true, 95), (66, true, 32), (67, true, 32), (68, true, 75), (69, true, 147), (70, true, 32), (71, true, 32), (72, true, 222), (73, true, 32), (74, true, 222), (75, true, 222), (76, true, 32), (77, true, 171), (78, true, 57), (79, true, 57), (80, true, 32), (81, true, 83), (82, true, 139), (83, true, 76), (84, true, 171), (85, true, 38), (86, true, 76), (87, true, 76), (88, true, 76), (89, true, 57), (90, true, 32), (91, true, 222), (92, true, 222), (93, true, 32), (94, true, 222), (95, true, 222), (96, true, 222), (97, true, 32), (98, true, 63), (99, true, 171), (100, true, 171), (101, true, 139), (102, true, 171), (103, true, 171), (104, true, 171), (105, false, 2096), (107, false, 2286), (109, true, 171), (110, true, 171)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse4_subset r hr

