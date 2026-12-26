import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse17

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse17)
    (cert := [(0, true, 6), (1, true, 10), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 10), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 10), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 14), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 14), (23, true, 5), (24, true, 2), (25, true, 2), (26, true, 5), (27, true, 5), (28, true, 4), (29, true, 4), (30, true, 14), (31, true, 4), (32, true, 4), (33, true, 14), (34, true, 4), (35, true, 14), (36, true, 14), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 2), (41, true, 2), (42, true, 10), (43, true, 4), (44, true, 5), (45, true, 4), (46, true, 5), (47, true, 5), (48, true, 4), (49, true, 4), (50, true, 14), (51, true, 4), (52, true, 2), (53, true, 2), (54, true, 6), (55, true, 8), (56, true, 4), (57, true, 14), (58, true, 14), (59, true, 5), (60, true, 4), (61, true, 5), (62, true, 5), (63, true, 4), (64, true, 4), (65, true, 14), (66, true, 4), (67, true, 4), (68, true, 14), (69, true, 4), (70, true, 14), (71, true, 14), (72, true, 4), (73, true, 5), (74, true, 10), (75, true, 4), (76, true, 2), (77, true, 4), (78, true, 8), (79, true, 5), (80, true, 10), (81, true, 10), (82, true, 5), (83, true, 4), (84, true, 14), (85, true, 14), (86, true, 4), (87, true, 14), (88, true, 14), (89, true, 14), (90, true, 4), (91, true, 1), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (96, true, 10), (97, true, 10), (98, false, 130), (99, true, 10), (100, false, 89), (101, false, 131)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse17_subset r hr

