import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse68

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf68 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse68)
    (cert := [(0, true, 50), (1, true, 50), (2, true, 50), (3, true, 25), (4, true, 25), (5, true, 50), (6, true, 50), (7, true, 50), (8, true, 50), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 54), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 54), (20, true, 25), (21, true, 4), (22, true, 25), (23, true, 25), (24, true, 4), (25, true, 4), (26, true, 54), (27, true, 4), (28, true, 4), (29, true, 20), (30, true, 34), (31, true, 4), (32, true, 54), (33, true, 54), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 12), (39, true, 42), (40, true, 25), (41, true, 4), (42, true, 25), (43, true, 25), (44, true, 4), (45, true, 4), (46, true, 54), (47, true, 4), (48, true, 4), (49, true, 46), (50, true, 2), (51, true, 6), (52, true, 4), (53, true, 54), (54, true, 54), (55, true, 25), (56, true, 4), (57, true, 25), (58, true, 25), (59, true, 4), (60, true, 4), (61, true, 54), (62, true, 4), (63, true, 4), (64, true, 14), (65, true, 40), (66, true, 4), (67, true, 54), (68, true, 54), (69, true, 4), (70, true, 50), (71, true, 25), (72, true, 4), (73, true, 16), (74, true, 38), (75, true, 25), (76, true, 50), (77, true, 25), (78, true, 25), (79, true, 25), (80, true, 4), (81, true, 54), (82, true, 54), (83, true, 4), (84, true, 32), (85, true, 22), (86, true, 4), (87, true, 50), (88, true, 54), (89, true, 4), (90, true, 21), (91, true, 50), (92, true, 50), (93, true, 46), (94, true, 50), (95, true, 50), (96, true, 50), (97, true, 50), (98, false, 50), (99, true, 50), (100, false, 331), (101, false, 489)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse68_subset r hr

