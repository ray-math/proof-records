import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse18

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse18)
    (cert := [(0, true, 130), (1, true, 171), (2, true, 171), (3, true, 171), (4, true, 171), (5, true, 171), (6, true, 171), (7, true, 19), (8, true, 41), (9, true, 41), (10, true, 41), (11, true, 41), (12, true, 41), (13, true, 231), (14, true, 41), (15, true, 41), (16, true, 41), (17, true, 41), (18, true, 231), (19, true, 95), (20, true, 41), (21, true, 95), (22, true, 95), (23, true, 41), (24, true, 41), (25, true, 231), (26, true, 41), (27, true, 41), (28, true, 231), (29, true, 41), (30, true, 231), (31, true, 231), (32, true, 41), (33, true, 41), (34, true, 41), (35, true, 12), (36, true, 29), (37, true, 113), (38, true, 118), (39, true, 38), (40, true, 57), (41, true, 24), (42, true, 17), (43, true, 76), (44, true, 19), (45, true, 38), (46, true, 57), (47, true, 41), (48, true, 41), (49, true, 231), (50, true, 12), (51, true, 29), (52, true, 41), (53, true, 171), (54, true, 60), (55, true, 41), (56, true, 231), (57, true, 231), (58, true, 95), (59, true, 41), (60, true, 95), (61, true, 95), (62, true, 41), (63, true, 41), (64, true, 142), (65, true, 89), (66, true, 41), (67, true, 41), (68, true, 231), (69, true, 41), (70, true, 231), (71, true, 231), (72, true, 41), (73, true, 38), (74, true, 76), (75, true, 171), (76, true, 41), (77, true, 94), (78, true, 7), (79, true, 130), (80, true, 76), (81, true, 171), (82, true, 38), (83, true, 171), (84, true, 76), (85, true, 38), (86, true, 41), (87, true, 231), (88, true, 231), (89, true, 41), (90, true, 231), (91, true, 231), (92, true, 231), (93, true, 41), (94, true, 54), (95, true, 171), (96, true, 171), (97, true, 171), (98, true, 171), (99, true, 171), (100, true, 171), (101, false, 2720), (102, true, 171), (103, false, 1986), (104, true, 171)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse18_subset r hr

