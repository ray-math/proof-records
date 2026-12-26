import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse3)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 15), (3, true, 15), (4, true, 15), (5, true, 15), (6, true, 15), (7, true, 15), (8, true, 30), (9, true, 15), (10, true, 15), (11, true, 30), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 38), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 8), (22, true, 38), (23, true, 15), (24, true, 8), (25, true, 15), (26, true, 15), (27, true, 8), (28, true, 8), (29, true, 38), (30, true, 8), (31, true, 8), (32, true, 38), (33, true, 8), (34, true, 38), (35, true, 38), (36, true, 8), (37, true, 8), (38, true, 8), (39, true, 8), (40, true, 2), (41, true, 14), (42, true, 22), (43, true, 15), (44, true, 8), (45, true, 15), (46, true, 15), (47, true, 8), (48, true, 8), (49, true, 38), (50, true, 8), (51, true, 8), (52, true, 4), (53, true, 4), (54, true, 30), (55, true, 8), (56, true, 38), (57, true, 38), (58, true, 15), (59, true, 8), (60, true, 15), (61, true, 15), (62, true, 8), (63, true, 8), (64, true, 38), (65, true, 8), (66, true, 8), (67, true, 38), (68, true, 8), (69, true, 38), (70, true, 38), (71, true, 8), (72, true, 30), (73, true, 15), (74, true, 8), (75, true, 14), (76, true, 10), (77, true, 14), (78, true, 30), (79, true, 15), (80, true, 30), (81, true, 15), (82, true, 8), (83, true, 38), (84, true, 38), (85, true, 8), (86, true, 38), (87, true, 38), (88, true, 38), (89, true, 8), (90, true, 7), (91, true, 30), (92, true, 30), (93, true, 22), (94, true, 30), (95, true, 30), (96, true, 30), (97, false, 292), (99, false, 399), (101, true, 30), (102, false, 199), (103, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse3_subset r hr

