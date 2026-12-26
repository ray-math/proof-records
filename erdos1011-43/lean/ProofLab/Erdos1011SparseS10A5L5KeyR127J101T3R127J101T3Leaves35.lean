import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse35

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse35)
    (cert := [(0, true, 38), (1, true, 38), (2, true, 18), (3, true, 38), (4, true, 38), (5, true, 38), (6, true, 1), (7, true, 19), (8, true, 38), (9, true, 38), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 42), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 42), (21, true, 19), (22, true, 4), (23, true, 19), (24, true, 19), (25, true, 4), (26, true, 4), (27, true, 42), (28, true, 4), (29, true, 4), (30, true, 42), (31, true, 4), (32, true, 42), (33, true, 42), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 12), (39, true, 30), (40, true, 19), (41, true, 1), (42, true, 3), (43, true, 19), (44, true, 19), (45, true, 4), (46, true, 4), (47, true, 25), (48, true, 17), (49, true, 4), (50, true, 4), (51, true, 42), (52, true, 4), (53, true, 42), (54, true, 42), (55, true, 1), (56, true, 18), (57, true, 4), (58, true, 19), (59, true, 19), (60, true, 4), (61, true, 4), (62, true, 42), (63, true, 4), (64, true, 4), (65, true, 8), (66, true, 34), (67, true, 4), (68, true, 42), (69, true, 42), (70, true, 4), (71, true, 19), (72, true, 19), (73, true, 19), (74, true, 4), (75, true, 30), (76, true, 12), (77, true, 37), (78, true, 20), (79, true, 38), (80, true, 19), (81, true, 4), (82, true, 42), (83, true, 42), (84, true, 4), (85, true, 42), (86, true, 42), (87, true, 42), (88, true, 4), (89, true, 15), (90, true, 38), (91, true, 38), (92, true, 34), (93, true, 38), (94, true, 38), (95, true, 38), (96, true, 38), (99, true, 38), (100, false, 372), (101, true, 38), (102, false, 418)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse35_subset r hr

