import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse6

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse6)
    (cert := [(0, true, 171), (1, true, 171), (2, true, 171), (3, true, 171), (4, true, 171), (5, true, 171), (6, true, 171), (7, true, 19), (8, true, 41), (9, true, 41), (10, true, 41), (11, true, 41), (12, true, 41), (13, true, 231), (14, true, 41), (15, true, 41), (16, true, 41), (17, true, 41), (18, true, 231), (19, true, 95), (20, true, 41), (21, true, 76), (22, true, 19), (23, true, 95), (24, true, 41), (25, true, 41), (26, true, 231), (27, true, 41), (28, true, 41), (29, true, 231), (30, true, 41), (31, true, 231), (32, true, 231), (33, true, 29), (34, true, 12), (35, true, 41), (36, true, 41), (37, true, 41), (38, true, 60), (39, true, 171), (40, true, 95), (41, true, 41), (42, true, 95), (43, true, 95), (44, true, 41), (45, true, 41), (46, true, 231), (47, true, 41), (48, true, 12), (49, true, 29), (50, true, 89), (51, true, 142), (52, true, 41), (53, true, 231), (54, true, 231), (55, true, 76), (56, true, 19), (57, true, 41), (58, true, 38), (59, true, 57), (60, true, 76), (61, true, 19), (62, true, 29), (63, true, 12), (64, true, 41), (65, true, 89), (66, true, 24), (67, true, 118), (68, true, 41), (69, true, 41), (70, true, 231), (71, true, 41), (72, true, 231), (73, true, 231), (74, true, 41), (75, true, 76), (76, true, 171), (77, true, 38), (78, true, 41), (79, true, 142), (80, true, 89), (81, true, 114), (82, true, 171), (83, true, 171), (84, true, 57), (85, true, 57), (86, true, 41), (87, true, 231), (88, true, 231), (89, true, 41), (90, true, 231), (91, true, 231), (92, true, 231), (93, true, 41), (94, true, 54), (95, true, 171), (96, true, 130), (97, true, 171), (98, true, 171), (99, true, 171), (100, true, 171), (101, false, 2217), (103, false, 2489), (104, true, 171), (105, true, 171)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse6_subset r hr

