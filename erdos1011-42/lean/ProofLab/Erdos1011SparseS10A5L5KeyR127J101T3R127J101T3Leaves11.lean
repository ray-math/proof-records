import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse11

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse11)
    (cert := [(0, true, 380), (1, true, 380), (2, true, 380), (3, true, 380), (4, true, 380), (5, true, 310), (6, true, 380), (7, true, 380), (8, true, 50), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 380), (15, true, 54), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 434), (21, true, 215), (22, true, 4), (23, true, 215), (24, true, 215), (25, true, 4), (26, true, 4), (27, true, 434), (28, true, 4), (29, true, 4), (30, true, 434), (31, true, 4), (32, true, 434), (33, true, 434), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 170), (39, true, 264), (40, true, 35), (41, true, 180), (42, true, 4), (43, true, 165), (44, true, 50), (45, true, 215), (46, true, 4), (47, true, 4), (48, true, 244), (49, true, 190), (50, true, 4), (51, true, 4), (52, true, 306), (53, true, 128), (54, true, 4), (55, true, 66), (56, true, 368), (57, true, 318), (58, true, 116), (59, true, 200), (60, true, 15), (61, true, 4), (62, true, 215), (63, true, 165), (64, true, 50), (65, true, 4), (66, true, 4), (67, true, 434), (68, true, 4), (69, true, 4), (70, true, 434), (71, true, 4), (72, true, 434), (73, true, 434), (74, true, 4), (75, true, 130), (76, true, 185), (77, true, 330), (78, true, 4), (79, true, 372), (80, true, 62), (81, true, 70), (82, true, 380), (83, true, 195), (84, true, 380), (85, true, 115), (86, true, 150), (87, true, 4), (88, true, 434), (89, true, 434), (90, true, 4), (91, true, 434), (92, true, 434), (93, true, 434), (94, true, 4), (95, true, 211), (96, true, 380), (97, true, 380), (98, true, 380), (99, true, 376), (100, true, 380), (101, false, 2686), (103, true, 380), (104, false, 3074), (105, true, 380)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse11_subset r hr

