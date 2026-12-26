import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse15

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse15)
    (cert := [(0, true, 5), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 38), (6, true, 14), (7, true, 19), (8, true, 38), (9, true, 38), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 12), (16, true, 32), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 44), (22, true, 19), (23, true, 6), (24, true, 19), (25, true, 19), (26, true, 6), (27, true, 6), (28, true, 5), (29, true, 26), (30, true, 13), (31, true, 6), (32, true, 6), (33, true, 44), (34, true, 6), (35, true, 44), (36, true, 44), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 44), (42, true, 19), (43, true, 6), (44, true, 5), (45, true, 14), (46, true, 19), (47, true, 6), (48, true, 6), (49, true, 44), (50, true, 6), (51, true, 6), (52, true, 4), (53, true, 8), (54, true, 32), (55, true, 6), (56, true, 44), (57, true, 44), (58, true, 19), (59, true, 6), (60, true, 19), (61, true, 19), (62, true, 6), (63, true, 6), (64, true, 44), (65, true, 6), (66, true, 6), (67, true, 44), (68, true, 6), (69, true, 44), (70, true, 44), (71, true, 6), (72, true, 14), (73, true, 19), (74, true, 5), (75, true, 19), (76, true, 6), (77, true, 26), (78, true, 18), (79, true, 19), (80, true, 38), (81, true, 19), (82, true, 19), (83, true, 19), (84, true, 6), (85, true, 44), (86, true, 44), (87, true, 6), (88, true, 44), (89, true, 44), (90, true, 44), (91, true, 6), (92, true, 13), (93, true, 38), (94, true, 38), (95, true, 32), (96, true, 38), (97, true, 38), (98, true, 38), (99, false, 456), (101, true, 38), (102, true, 38), (103, true, 38), (104, false, 406)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse15_subset r hr

