import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse3)
    (cert := [(1, true, 40), (2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (7, true, 40), (8, true, 40), (9, true, 40), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 36), (18, true, 6), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 40), (29, true, 20), (30, true, 2), (31, true, 20), (35, true, 20), (36, true, 2), (37, true, 2), (38, true, 16), (39, true, 26), (42, true, 2), (43, true, 2), (45, true, 4), (47, true, 38), (48, true, 2), (50, true, 16), (51, true, 26), (54, true, 4), (55, true, 38), (56, true, 396), (57, true, 194), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 42), (65, true, 20), (66, true, 2), (67, true, 20), (69, true, 20), (70, true, 2), (71, true, 2), (73, true, 42), (74, true, 2), (75, true, 2), (76, true, 42), (77, true, 2), (78, true, 42), (79, true, 12), (80, true, 30), (82, true, 20), (84, true, 2), (86, true, 20), (88, true, 20), (89, true, 2), (90, true, 2), (91, true, 42), (92, true, 2), (93, true, 2), (94, true, 42), (95, true, 2), (96, true, 42), (97, true, 42), (98, true, 2), (99, true, 40), (100, true, 20), (102, true, 2), (103, true, 42), (105, true, 40), (108, true, 20), (110, true, 40), (111, true, 20), (114, true, 2), (115, true, 42), (116, true, 42), (117, true, 2), (118, true, 42), (119, true, 42), (120, true, 6), (121, true, 36), (123, true, 1), (124, true, 19), (125, true, 40), (126, true, 40), (128, true, 38), (129, true, 40), (132, false, 396), (133, false, 194), (135, true, 40), (136, true, 40), (137, true, 40), (138, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse3)
    (cert := [(0, true, 15), (1, true, 15), (3, true, 15), (4, true, 15), (6, true, 15), (9, true, 15), (10, true, 15), (11, true, 5), (17, true, 15), (18, true, 5), (24, true, 5), (26, true, 15), (27, true, 5), (28, true, 15), (31, true, 14), (32, true, 6), (33, true, 5), (34, true, 15), (40, true, 10), (41, true, 10), (44, true, 15), (46, true, 5), (49, true, 15), (52, true, 5), (53, true, 10), (55, true, 10), (56, true, 185), (57, true, 55), (58, true, 75), (63, true, 20), (64, true, 20), (67, true, 3), (68, true, 17), (69, true, 20), (72, true, 20), (76, true, 20), (78, true, 20), (79, true, 10), (81, true, 10), (83, true, 20), (85, true, 3), (86, true, 17), (87, true, 20), (91, true, 20), (94, true, 20), (96, true, 20), (97, true, 20), (99, true, 10), (101, true, 30), (103, true, 20), (104, true, 2), (105, true, 8), (106, true, 17), (107, true, 17), (109, true, 20), (111, true, 40), (112, true, 10), (113, true, 10), (115, true, 20), (116, true, 20), (118, true, 20), (119, true, 20), (120, true, 15), (121, true, 5), (122, true, 10), (126, true, 15), (127, true, 15), (128, true, 15), (129, true, 15), (131, false, 75), (132, false, 185), (133, false, 55), (134, true, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse3_subset r hr


end ProofLab.Erdos1011N41
