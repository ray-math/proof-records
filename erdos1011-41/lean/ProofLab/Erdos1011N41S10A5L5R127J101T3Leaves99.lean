import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse99

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf198 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse99)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 4), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 4), (19, true, 1), (20, true, 2), (21, true, 1), (22, true, 1), (23, true, 2), (24, true, 2), (25, true, 4), (26, true, 2), (27, true, 2), (28, true, 4), (29, true, 2), (30, true, 4), (31, true, 4), (32, true, 28), (34, true, 2), (35, true, 1), (36, true, 1), (37, true, 2), (39, true, 2), (41, true, 2), (43, true, 2), (45, true, 4), (49, true, 1), (50, true, 2), (51, true, 1), (52, true, 1), (53, true, 2), (54, true, 2), (55, true, 4), (57, true, 2), (58, true, 2), (60, true, 4), (62, true, 2), (63, true, 4), (64, true, 4), (65, true, 1), (66, true, 2), (68, true, 1), (69, true, 1), (71, true, 2), (73, true, 2), (75, true, 4), (78, true, 2), (79, true, 2), (80, true, 4), (81, true, 2), (82, true, 4), (83, true, 4), (86, true, 2), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 2), (93, true, 4), (95, true, 2), (96, true, 1), (97, true, 2), (98, true, 1), (99, true, 2), (100, true, 4), (101, true, 4), (102, true, 2), (103, true, 4), (104, true, 4), (105, true, 4), (106, true, 1), (109, true, 2), (110, true, 2), (112, true, 2), (113, true, 2), (114, true, 2), (115, false, 54), (116, true, 2), (117, false, 52), (118, true, 2), (119, true, 4), (121, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse99_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf199 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse99)
    (cert := [(0, true, 38), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 38), (6, true, 38), (7, true, 8), (8, true, 8), (9, true, 8), (11, true, 8), (12, true, 8), (13, true, 46), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 46), (19, true, 19), (20, true, 8), (21, true, 19), (22, true, 19), (23, true, 8), (24, true, 8), (25, true, 46), (26, true, 8), (27, true, 8), (28, true, 46), (29, true, 8), (30, true, 46), (31, true, 46), (33, true, 38), (34, true, 38), (35, true, 19), (36, true, 19), (38, true, 8), (40, true, 8), (42, true, 8), (44, true, 8), (46, true, 2), (47, true, 14), (48, true, 30), (49, true, 19), (50, true, 8), (51, true, 19), (52, true, 19), (53, true, 8), (54, true, 8), (55, true, 46), (56, true, 8), (58, true, 8), (59, true, 8), (61, true, 38), (62, true, 8), (63, true, 46), (64, true, 46), (65, true, 19), (67, true, 8), (68, true, 19), (69, true, 19), (70, true, 8), (72, true, 8), (74, true, 12), (76, true, 22), (77, true, 12), (78, true, 8), (79, true, 8), (80, true, 46), (81, true, 8), (82, true, 46), (83, true, 46), (84, true, 6), (85, true, 2), (87, true, 19), (88, true, 19), (89, true, 19), (91, true, 8), (92, true, 8), (94, true, 38), (95, true, 38), (96, true, 19), (97, true, 38), (98, true, 19), (99, true, 8), (100, true, 46), (101, true, 46), (102, true, 8), (103, true, 46), (104, true, 46), (105, true, 46), (107, true, 8), (108, true, 11), (109, true, 38), (110, true, 38), (111, true, 30), (112, true, 38), (113, true, 38), (114, true, 38), (115, false, 486), (116, true, 38), (117, false, 448), (118, true, 38), (119, true, 76), (121, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse99_subset r hr


end ProofLab.Erdos1011N41
