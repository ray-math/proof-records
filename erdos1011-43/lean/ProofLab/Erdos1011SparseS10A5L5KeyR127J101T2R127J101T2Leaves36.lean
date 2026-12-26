import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse36

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse36)
    (cert := [(0, true, 50), (1, true, 50), (2, true, 50), (3, true, 50), (4, true, 50), (5, true, 50), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 50), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 4), (18, true, 48), (19, true, 25), (20, true, 2), (21, true, 25), (22, true, 25), (23, true, 2), (24, true, 2), (25, true, 42), (26, true, 10), (27, true, 2), (28, true, 2), (29, true, 48), (30, true, 4), (31, true, 2), (32, true, 38), (33, true, 14), (34, true, 34), (35, true, 18), (36, true, 490), (37, true, 170), (38, true, 50), (39, true, 2), (40, true, 50), (41, true, 50), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 52), (46, true, 25), (47, true, 2), (48, true, 25), (49, true, 25), (50, true, 2), (51, true, 2), (52, true, 52), (53, true, 2), (54, true, 2), (55, true, 52), (56, true, 2), (57, true, 52), (58, true, 52), (59, true, 25), (60, true, 2), (61, true, 25), (62, true, 50), (63, true, 50), (64, true, 25), (65, true, 25), (66, true, 25), (67, true, 2), (68, true, 2), (69, true, 52), (70, true, 2), (71, true, 2), (72, true, 52), (73, true, 2), (74, true, 52), (75, true, 52), (76, true, 2), (77, true, 25), (78, true, 25), (79, true, 25), (80, true, 2), (81, true, 52), (82, true, 50), (83, true, 25), (84, true, 25), (85, true, 25), (86, true, 25), (87, true, 2), (88, true, 52), (89, true, 52), (90, true, 2), (91, true, 52), (92, true, 52), (93, true, 26), (94, true, 26), (95, true, 2), (96, true, 23), (97, true, 50), (98, true, 50), (99, true, 48), (100, true, 50), (101, true, 50), (102, false, 490), (103, false, 170), (104, true, 50), (105, true, 50), (106, true, 50), (107, true, 150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse36_subset r hr

