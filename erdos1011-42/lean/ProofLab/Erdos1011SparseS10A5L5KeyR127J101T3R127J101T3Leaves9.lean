import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse9

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse9)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 15), (3, true, 15), (4, true, 30), (5, true, 15), (6, true, 15), (7, true, 30), (8, true, 15), (9, true, 15), (10, true, 30), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 38), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 38), (22, true, 15), (23, true, 8), (24, true, 15), (25, true, 15), (26, true, 8), (27, true, 8), (28, true, 38), (29, true, 8), (30, true, 8), (31, true, 38), (32, true, 8), (33, true, 38), (34, true, 38), (35, true, 8), (36, true, 2), (37, true, 6), (38, true, 8), (39, true, 8), (40, true, 8), (41, true, 30), (42, true, 15), (43, true, 8), (44, true, 15), (45, true, 15), (46, true, 4), (47, true, 4), (48, true, 8), (49, true, 24), (50, true, 14), (51, true, 8), (52, true, 8), (53, true, 38), (54, true, 8), (55, true, 38), (56, true, 38), (57, true, 15), (58, true, 8), (59, true, 15), (60, true, 15), (61, true, 8), (62, true, 8), (63, true, 38), (64, true, 8), (65, true, 8), (66, true, 38), (67, true, 8), (68, true, 38), (69, true, 38), (70, true, 2), (71, true, 6), (72, true, 30), (73, true, 15), (74, true, 8), (75, true, 24), (76, true, 14), (77, true, 30), (78, true, 15), (79, true, 30), (80, true, 15), (81, true, 8), (82, true, 38), (83, true, 38), (84, true, 8), (85, true, 38), (86, true, 38), (87, true, 38), (88, true, 8), (89, true, 7), (90, true, 30), (91, true, 30), (92, true, 22), (93, true, 30), (94, true, 30), (95, true, 30), (96, false, 345), (98, true, 30), (99, false, 246), (101, true, 30), (102, false, 299)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse9_subset r hr

