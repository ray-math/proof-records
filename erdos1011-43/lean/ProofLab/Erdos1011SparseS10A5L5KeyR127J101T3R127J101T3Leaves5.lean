import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse5

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse5)
    (cert := [(0, true, 85), (1, true, 85), (2, true, 85), (3, true, 85), (4, true, 85), (5, true, 85), (6, true, 85), (7, true, 40), (8, true, 5), (9, true, 33), (10, true, 33), (11, true, 33), (12, true, 33), (13, true, 33), (14, true, 123), (15, true, 33), (16, true, 33), (17, true, 33), (18, true, 33), (19, true, 123), (20, true, 45), (21, true, 14), (22, true, 19), (23, true, 40), (24, true, 5), (25, true, 45), (26, true, 33), (27, true, 33), (28, true, 123), (29, true, 33), (30, true, 33), (31, true, 123), (32, true, 33), (33, true, 123), (34, true, 123), (35, true, 33), (36, true, 33), (37, true, 33), (38, true, 33), (39, true, 19), (40, true, 19), (41, true, 85), (42, true, 45), (43, true, 33), (44, true, 45), (45, true, 45), (46, true, 33), (47, true, 33), (48, true, 123), (49, true, 33), (50, true, 19), (51, true, 14), (52, true, 52), (53, true, 71), (54, true, 33), (55, true, 123), (56, true, 123), (57, true, 40), (58, true, 5), (59, true, 33), (60, true, 30), (61, true, 15), (62, true, 40), (63, true, 5), (64, true, 33), (65, true, 33), (66, true, 123), (67, true, 33), (68, true, 33), (69, true, 123), (70, true, 33), (71, true, 123), (72, true, 123), (73, true, 33), (74, true, 85), (75, true, 50), (76, true, 33), (77, true, 71), (78, true, 52), (79, true, 50), (80, true, 85), (81, true, 85), (82, true, 35), (83, true, 15), (84, true, 33), (85, true, 123), (86, true, 123), (87, true, 33), (88, true, 123), (89, true, 123), (90, true, 123), (91, true, 33), (92, true, 12), (93, true, 85), (94, true, 52), (95, true, 85), (96, true, 85), (97, true, 85), (98, true, 85), (99, false, 1125), (101, false, 1132), (102, true, 85), (103, false, 678)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse5_subset r hr

