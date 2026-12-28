import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse117

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf234 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse117)
    (cert := [(0, true, 32), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 38), (6, true, 38), (7, true, 6), (8, true, 6), (10, true, 6), (12, true, 6), (14, true, 6), (15, true, 14), (17, true, 30), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 44), (23, true, 19), (24, true, 6), (25, true, 19), (26, true, 19), (27, true, 6), (30, true, 6), (31, true, 26), (32, true, 18), (33, true, 6), (34, true, 6), (35, true, 44), (36, true, 6), (37, true, 44), (38, true, 44), (39, true, 324), (42, true, 38), (43, true, 6), (45, true, 6), (47, true, 6), (50, true, 6), (51, true, 44), (53, true, 19), (54, true, 6), (56, true, 19), (57, true, 19), (59, true, 6), (61, true, 6), (62, true, 44), (64, true, 6), (66, true, 4), (68, true, 2), (69, true, 44), (71, true, 6), (72, true, 44), (76, true, 6), (77, true, 38), (78, true, 19), (79, true, 6), (81, true, 19), (82, true, 19), (84, true, 6), (85, true, 6), (87, true, 44), (89, true, 6), (90, true, 6), (91, true, 44), (92, true, 6), (93, true, 44), (94, true, 44), (96, true, 6), (97, true, 38), (98, true, 19), (99, true, 6), (101, true, 44), (103, true, 38), (104, true, 19), (105, true, 19), (106, true, 19), (107, true, 19), (108, true, 6), (111, true, 44), (113, true, 28), (114, true, 2), (116, true, 14), (117, true, 6), (118, true, 44), (119, true, 44), (120, true, 44), (121, true, 6), (122, true, 13), (123, true, 38), (124, true, 38), (125, true, 38), (126, true, 38), (127, false, 462), (128, true, 38), (129, true, 38), (131, true, 38), (132, true, 38), (134, true, 38), (135, true, 38), (137, false, 324), (138, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse117_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf235 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse117)
    (cert := [(0, true, 32), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 38), (6, true, 38), (7, true, 6), (9, true, 6), (10, true, 4), (11, true, 2), (13, true, 6), (14, true, 6), (16, true, 20), (17, true, 24), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 44), (23, true, 19), (24, true, 6), (25, true, 19), (26, true, 19), (28, true, 6), (29, true, 6), (31, true, 6), (32, true, 38), (33, true, 6), (34, true, 6), (35, true, 44), (36, true, 6), (37, true, 44), (38, true, 44), (40, true, 38), (41, true, 324), (44, true, 6), (46, true, 6), (48, true, 6), (49, true, 6), (52, true, 44), (53, true, 19), (55, true, 6), (56, true, 19), (57, true, 19), (58, true, 6), (60, true, 6), (63, true, 44), (65, true, 6), (67, true, 6), (70, true, 44), (71, true, 6), (73, true, 6), (74, true, 38), (75, true, 44), (78, true, 19), (80, true, 6), (81, true, 19), (82, true, 19), (83, true, 6), (86, true, 6), (88, true, 44), (89, true, 6), (90, true, 6), (91, true, 44), (92, true, 6), (93, true, 44), (94, true, 44), (95, true, 6), (97, true, 38), (98, true, 19), (100, true, 6), (102, true, 44), (103, true, 38), (104, true, 19), (105, true, 19), (106, true, 19), (107, true, 19), (108, true, 6), (109, true, 22), (110, true, 8), (112, true, 14), (115, true, 44), (117, true, 6), (118, true, 44), (119, true, 44), (120, true, 44), (121, true, 6), (122, true, 13), (123, true, 38), (124, true, 38), (125, true, 38), (126, true, 38), (127, false, 462), (128, true, 38), (129, true, 38), (131, true, 38), (132, true, 38), (134, true, 38), (135, true, 38), (137, true, 38), (138, false, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse117_subset r hr


end ProofLab.Erdos1011N41
