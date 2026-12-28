import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse338

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf676 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1272, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1272, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse338)
    (cert := [(3, true, 2), (4, true, 2), (5, true, 2), (7, true, 1), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 2), (12, true, 2), (13, true, 2), (21, true, 1), (26, true, 1), (29, true, 2), (32, true, 2), (33, true, 2), (36, true, 1), (40, true, 1), (45, true, 1), (47, true, 1), (49, true, 8), (50, true, 2), (51, true, 2), (52, true, 17), (53, true, 2), (59, true, 1), (61, true, 15), (67, true, 2), (68, true, 2), (69, true, 13), (72, true, 1), (75, true, 1), (78, true, 1), (79, true, 1), (80, true, 2), (83, true, 2), (86, true, 2), (89, true, 1), (92, true, 1), (94, true, 1), (95, true, 1), (97, true, 4), (102, true, 1), (105, true, 4), (106, true, 2), (107, true, 2), (108, true, 2), (109, true, 2), (111, true, 1), (114, true, 1), (116, true, 1), (117, true, 1), (119, true, 1), (121, true, 1), (124, true, 2), (125, true, 2), (126, true, 2), (127, true, 1), (128, true, 2), (129, true, 2), (131, false, 8), (132, true, 2), (133, true, 2), (134, true, 19), (135, true, 13), (139, false, 17)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse338_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf677 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1272, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1272, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse338)
    (cert := [(0, true, 48), (1, true, 50), (2, true, 50), (6, true, 50), (11, true, 50), (12, true, 50), (13, true, 50), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 44), (20, true, 8), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (27, true, 6), (28, true, 46), (30, true, 25), (31, true, 2), (32, true, 25), (33, true, 25), (34, true, 2), (35, true, 2), (36, true, 32), (37, true, 20), (38, true, 2), (39, true, 2), (40, true, 48), (41, true, 4), (42, true, 2), (43, true, 48), (44, true, 4), (46, true, 8), (48, true, 44), (49, true, 386), (50, true, 50), (51, true, 50), (53, true, 50), (54, true, 2), (55, true, 274), (56, true, 2), (57, true, 2), (58, true, 2), (60, true, 52), (62, true, 50), (63, true, 50), (64, true, 50), (65, true, 2), (66, true, 25), (68, true, 50), (70, true, 2), (71, true, 2), (72, true, 52), (73, true, 2), (74, true, 2), (76, true, 52), (77, true, 2), (78, true, 52), (79, true, 52), (81, true, 25), (82, true, 2), (84, true, 25), (85, true, 25), (87, true, 2), (88, true, 2), (89, true, 52), (90, true, 2), (91, true, 2), (92, true, 52), (93, true, 2), (94, true, 52), (95, true, 52), (96, true, 2), (98, true, 25), (99, true, 25), (100, true, 25), (101, true, 2), (102, true, 52), (103, true, 50), (104, true, 25), (107, true, 25), (108, true, 50), (110, true, 2), (111, true, 52), (112, true, 42), (113, true, 10), (115, true, 2), (116, true, 52), (118, true, 52), (120, true, 52), (122, true, 2), (123, true, 23), (124, true, 50), (127, true, 50), (128, true, 50), (129, true, 50), (131, false, 386), (132, true, 50), (133, true, 50), (134, true, 50), (135, true, 25), (139, true, 125), (140, false, 274)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse338_subset r hr


end ProofLab.Erdos1011N41
