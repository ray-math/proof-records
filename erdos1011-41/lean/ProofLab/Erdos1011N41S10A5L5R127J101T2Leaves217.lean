import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse217

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf434 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse217)
    (cert := [(2, true, 10), (3, true, 10), (5, true, 3), (6, true, 10), (9, true, 10), (10, true, 7), (11, true, 10), (13, true, 10), (14, true, 10), (18, true, 3), (20, true, 3), (21, true, 10), (22, true, 10), (25, true, 10), (27, true, 3), (28, true, 3), (31, true, 3), (34, true, 3), (35, true, 10), (37, true, 1), (38, true, 2), (40, true, 10), (41, true, 10), (43, true, 10), (44, true, 57), (47, true, 10), (49, true, 3), (52, true, 3), (54, true, 2), (55, true, 1), (56, true, 1), (58, true, 2), (59, true, 10), (60, true, 10), (61, true, 57), (63, true, 10), (66, true, 10), (67, true, 3), (68, true, 3), (69, true, 3), (72, true, 3), (74, true, 47), (75, true, 20), (76, true, 3), (79, true, 10), (80, true, 10), (81, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (86, true, 1), (87, true, 2), (89, true, 3), (90, true, 3), (92, true, 3), (93, true, 3), (95, true, 3), (96, true, 2), (97, true, 10), (98, true, 10), (99, true, 10), (100, true, 7), (101, true, 10), (102, true, 10), (105, true, 10), (108, true, 67), (109, true, 47), (111, true, 20), (112, false, 67)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse217_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf435 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse217)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 67), (4, true, 3), (7, true, 7), (8, true, 10), (11, true, 10), (12, true, 10), (13, true, 3), (15, true, 7), (16, true, 10), (17, true, 3), (19, true, 3), (21, true, 10), (23, true, 10), (24, true, 7), (25, true, 3), (26, true, 1), (27, true, 2), (29, true, 3), (30, true, 2), (32, true, 1), (33, true, 3), (35, true, 10), (36, true, 17), (38, true, 3), (39, true, 10), (42, true, 10), (44, true, 94), (45, true, 10), (46, true, 77), (47, true, 3), (48, true, 7), (50, true, 3), (51, true, 3), (53, true, 1), (54, true, 2), (57, true, 3), (59, true, 10), (60, true, 10), (62, true, 47), (63, true, 10), (64, true, 67), (65, true, 10), (67, true, 3), (68, true, 3), (70, true, 3), (71, true, 3), (73, true, 7), (74, true, 77), (75, true, 20), (77, true, 3), (78, true, 20), (82, true, 10), (84, true, 20), (85, true, 10), (87, true, 3), (88, true, 2), (89, true, 1), (91, true, 3), (92, true, 3), (93, true, 2), (94, true, 1), (95, true, 3), (96, true, 2), (97, true, 10), (98, true, 10), (99, true, 7), (100, true, 10), (101, true, 10), (102, true, 10), (105, true, 10), (108, true, 181), (109, true, 84), (110, false, 67), (111, true, 20), (112, true, 37), (113, false, 17)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse217_subset r hr


end ProofLab.Erdos1011N41
