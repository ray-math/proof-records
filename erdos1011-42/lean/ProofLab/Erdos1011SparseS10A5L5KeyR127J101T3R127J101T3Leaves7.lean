import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse7

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse7)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 7), (5, true, 7), (6, true, 14), (7, true, 14), (8, true, 7), (9, true, 7), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 24), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 24), (21, true, 7), (22, true, 10), (23, true, 7), (24, true, 7), (25, true, 10), (26, true, 10), (27, true, 24), (28, true, 10), (29, true, 10), (30, true, 24), (31, true, 10), (32, true, 24), (33, true, 24), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 24), (39, true, 7), (40, true, 10), (41, true, 7), (42, true, 7), (43, true, 10), (44, true, 10), (45, true, 24), (46, true, 10), (47, true, 6), (48, true, 4), (49, true, 24), (50, true, 10), (51, true, 24), (52, true, 24), (53, true, 7), (54, true, 2), (55, true, 8), (56, true, 7), (57, true, 7), (58, true, 10), (59, true, 10), (60, true, 24), (61, true, 10), (62, true, 10), (63, true, 24), (64, true, 10), (65, true, 24), (66, true, 24), (67, true, 4), (68, true, 6), (69, true, 7), (70, true, 7), (71, true, 7), (72, true, 4), (73, true, 6), (74, true, 6), (75, true, 14), (76, true, 4), (77, true, 14), (78, true, 7), (79, true, 14), (80, true, 7), (81, true, 10), (82, true, 24), (83, true, 24), (84, true, 10), (85, true, 24), (86, true, 24), (87, true, 24), (88, true, 3), (89, true, 4), (90, true, 14), (91, true, 14), (92, true, 4), (93, true, 14), (94, true, 14), (95, true, 14), (96, false, 224), (98, true, 14), (99, false, 105), (101, false, 207), (102, false, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse7_subset r hr

