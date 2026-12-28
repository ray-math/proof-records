import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse155

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf310 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse155)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (13, true, 30), (20, true, 30), (22, true, 22), (24, true, 22), (25, true, 22), (32, true, 30), (35, true, 30), (38, true, 30), (41, true, 30), (42, true, 60), (44, true, 510), (45, true, 30), (46, true, 30), (47, true, 240), (48, true, 210), (52, true, 30), (53, true, 30), (54, true, 30), (56, true, 22), (57, true, 8), (58, true, 14), (59, true, 30), (60, true, 660), (61, true, 30), (64, true, 30), (68, true, 30), (70, true, 30), (71, true, 30), (72, true, 60), (73, true, 8), (74, true, 14), (78, true, 22), (79, true, 22), (80, true, 120), (85, true, 30), (88, true, 30), (90, true, 30), (91, true, 30), (92, true, 60), (96, true, 52), (98, true, 30), (99, true, 8), (100, true, 30), (102, true, 14), (103, true, 2), (104, true, 12), (106, true, 16), (107, true, 36), (108, true, 8), (109, true, 6), (111, true, 30), (112, true, 30), (113, true, 60), (115, true, 30), (116, true, 30), (117, true, 60), (118, true, 30), (120, true, 60), (121, true, 60), (122, true, 7), (124, true, 8), (125, true, 30), (126, true, 240), (127, true, 540), (128, true, 30), (129, false, 510), (131, true, 60), (132, false, 210), (133, true, 240), (134, true, 720), (135, false, 120), (136, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse155_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf311 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse155)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (14, true, 28), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 12), (21, true, 16), (22, true, 11), (23, true, 6), (24, true, 11), (25, true, 11), (26, true, 2), (27, true, 4), (28, true, 2), (29, true, 4), (30, true, 20), (31, true, 8), (33, true, 6), (34, true, 6), (36, true, 28), (37, true, 6), (39, true, 28), (40, true, 28), (43, true, 50), (44, true, 500), (45, true, 22), (46, true, 16), (47, true, 476), (48, true, 238), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 28), (53, true, 11), (55, true, 6), (56, true, 11), (57, true, 11), (59, true, 22), (60, true, 522), (61, true, 238), (62, true, 6), (63, true, 6), (64, true, 28), (65, true, 216), (66, true, 6), (67, true, 6), (68, true, 28), (69, true, 6), (70, true, 28), (71, true, 28), (72, true, 50), (73, true, 11), (75, true, 6), (76, true, 5), (77, true, 6), (79, true, 11), (81, true, 22), (82, true, 22), (83, true, 6), (84, true, 6), (85, true, 28), (86, true, 6), (87, true, 6), (88, true, 28), (89, true, 6), (90, true, 28), (91, true, 28), (92, true, 50), (93, true, 6), (94, true, 11), (95, true, 22), (97, true, 6), (98, true, 28), (99, true, 11), (100, true, 17), (101, true, 5), (105, true, 11), (106, true, 22), (110, true, 6), (111, true, 28), (112, true, 28), (113, true, 50), (114, true, 6), (115, true, 28), (116, true, 28), (117, true, 50), (119, true, 28), (120, true, 50), (121, true, 50), (123, true, 6), (124, true, 5), (125, true, 16), (126, true, 260), (127, true, 522), (128, true, 22), (129, false, 500), (130, false, 6), (131, true, 38), (132, false, 238), (133, true, 476), (134, true, 782), (135, true, 44), (136, false, 216)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse155_subset r hr


end ProofLab.Erdos1011N41
