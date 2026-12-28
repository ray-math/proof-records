import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse36

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse36)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (16, true, 18), (23, true, 18), (24, true, 18), (27, true, 14), (28, true, 4), (29, true, 18), (34, true, 18), (38, true, 18), (40, true, 18), (41, true, 18), (44, true, 162), (45, true, 18), (47, true, 18), (52, true, 18), (53, true, 12), (54, true, 6), (57, true, 6), (58, true, 12), (59, true, 18), (64, true, 18), (68, true, 18), (71, true, 18), (74, true, 18), (75, true, 2), (76, true, 14), (77, true, 2), (80, true, 18), (81, true, 18), (84, true, 18), (87, true, 18), (89, true, 18), (90, true, 18), (94, true, 8), (96, true, 20), (97, true, 8), (101, true, 18), (103, true, 16), (104, true, 20), (105, true, 2), (106, true, 20), (107, true, 36), (111, true, 18), (114, true, 18), (117, true, 18), (120, true, 18), (122, true, 18), (124, true, 18), (127, true, 9), (132, true, 18), (133, true, 18), (134, true, 18), (135, true, 18), (137, true, 36), (138, false, 162), (139, true, 18), (140, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse36_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf73 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse36)
    (cert := [(0, true, 44), (3, true, 50), (4, true, 50), (5, true, 50), (6, true, 50), (7, true, 50), (8, true, 50), (9, true, 50), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 56), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 32), (22, true, 24), (25, true, 25), (26, true, 6), (28, true, 25), (30, true, 25), (31, true, 6), (32, true, 6), (33, true, 56), (35, true, 6), (36, true, 6), (37, true, 56), (39, true, 6), (40, true, 56), (41, true, 20), (42, true, 28), (43, true, 8), (44, true, 210), (45, true, 50), (46, true, 50), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 56), (55, true, 25), (56, true, 6), (57, true, 25), (60, true, 25), (61, true, 6), (62, true, 6), (63, true, 56), (65, true, 6), (66, true, 6), (67, true, 56), (69, true, 6), (70, true, 56), (72, true, 4), (73, true, 50), (74, true, 2), (75, true, 25), (78, true, 6), (79, true, 25), (81, true, 25), (82, true, 6), (83, true, 6), (84, true, 56), (85, true, 6), (86, true, 6), (87, true, 56), (88, true, 6), (89, true, 56), (91, true, 6), (92, true, 50), (93, true, 6), (95, true, 25), (97, true, 25), (98, true, 25), (99, true, 6), (100, true, 56), (102, true, 25), (104, true, 50), (108, true, 25), (109, true, 25), (110, true, 25), (112, true, 6), (113, true, 56), (115, true, 44), (116, true, 12), (118, true, 6), (119, true, 56), (121, true, 26), (123, true, 30), (125, true, 6), (126, true, 50), (128, true, 6), (129, true, 19), (130, true, 50), (131, true, 50), (134, true, 50), (135, true, 50), (137, true, 100), (138, false, 210), (139, true, 50), (140, true, 50), (141, false, 620)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse36_subset r hr


end ProofLab.Erdos1011N41
