import ProofLab.Erdos1011N41S10A5L7R503J405T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse7)
    (cert := [(0, true, 26), (4, true, 17), (6, true, 26), (7, true, 18), (8, true, 13), (9, true, 18), (10, true, 14), (11, true, 18), (12, true, 9), (13, true, 9), (14, true, 4), (15, true, 9), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 18), (34, true, 2), (35, true, 2), (36, true, 4), (37, true, 9), (38, true, 32), (40, true, 17), (41, true, 10), (42, true, 9), (43, true, 4), (44, true, 4), (45, true, 4), (46, true, 4), (48, true, 14), (49, true, 13), (50, true, 2), (51, true, 2), (52, true, 18), (53, true, 9), (54, true, 4), (55, true, 12), (56, true, 2), (57, true, 13), (59, true, 22), (60, true, 1), (61, true, 4), (62, true, 2), (63, true, 2), (64, true, 4), (65, true, 146), (66, true, 18), (67, true, 4), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 2), (72, true, 2), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 4), (78, true, 4), (79, true, 4), (80, true, 4), (81, true, 4), (82, true, 4), (83, true, 4), (84, true, 18), (86, true, 4), (87, true, 4), (88, true, 4), (89, true, 4), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 4), (97, true, 2), (98, true, 2), (102, true, 4), (103, true, 4), (104, true, 4), (106, true, 18), (107, true, 12), (109, true, 6), (111, true, 4), (112, true, 14), (114, true, 18), (115, true, 4), (116, true, 4), (117, true, 4), (118, true, 4), (119, true, 4), (120, true, 4), (121, true, 4), (122, true, 4), (123, true, 4), (124, true, 4), (125, true, 9), (126, true, 26), (127, true, 26), (128, true, 8), (129, true, 26), (130, true, 26), (131, true, 26), (132, true, 26), (133, true, 26), (134, true, 18), (135, true, 4), (136, true, 4), (137, true, 5), (138, true, 4), (139, false, 146), (140, false, 32), (141, false, 4), (142, false, 4), (143, false, 4), (144, false, 4), (145, false, 4), (146, false, 4), (147, false, 4), (148, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R503J405t3_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse7)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (7, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 5), (13, true, 5), (15, true, 5), (33, true, 10), (37, true, 5), (38, true, 10), (39, true, 6), (40, true, 6), (41, true, 3), (42, true, 5), (47, true, 5), (48, true, 5), (49, true, 5), (52, true, 10), (53, true, 5), (55, true, 6), (56, true, 3), (57, true, 6), (58, true, 1), (59, true, 11), (66, true, 10), (85, true, 10), (99, true, 10), (100, true, 10), (101, true, 10), (105, true, 10), (108, true, 10), (110, true, 10), (113, true, 10), (125, true, 5), (126, true, 10), (129, true, 10), (130, true, 10), (131, true, 10), (132, true, 10), (133, true, 10), (140, false, 10), (147, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R503J405t3_sparse7_subset r hr


end ProofLab.Erdos1011N41
