import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse278

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf556 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse278)
    (cert := [(0, true, 3), (1, true, 10), (2, true, 7), (3, true, 7), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 13), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 1), (22, true, 7), (23, true, 5), (24, true, 5), (25, true, 3), (27, true, 5), (28, true, 5), (29, true, 3), (30, true, 3), (31, true, 13), (33, true, 3), (34, true, 3), (35, true, 13), (38, true, 1), (39, true, 2), (40, true, 10), (42, true, 3), (43, true, 13), (45, true, 51), (46, true, 53), (47, true, 10), (48, true, 5), (49, true, 5), (50, true, 21), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 3), (55, true, 13), (56, true, 5), (58, true, 3), (59, true, 5), (60, true, 5), (61, true, 3), (62, true, 3), (63, true, 13), (65, true, 3), (66, true, 3), (67, true, 13), (69, true, 3), (70, true, 13), (72, true, 13), (74, true, 5), (75, true, 3), (76, true, 5), (77, true, 5), (79, true, 3), (80, true, 3), (81, true, 13), (82, true, 3), (83, true, 3), (84, true, 13), (85, true, 3), (86, true, 13), (87, true, 6), (88, true, 7), (89, true, 3), (90, true, 5), (92, true, 5), (93, true, 5), (94, true, 3), (96, true, 13), (98, true, 10), (99, true, 5), (100, true, 5), (101, true, 10), (102, true, 3), (103, true, 13), (104, true, 13), (106, true, 3), (107, true, 13), (108, true, 13), (110, true, 13), (111, true, 3), (112, true, 2), (114, true, 10), (115, true, 10), (116, true, 10), (117, true, 10), (119, false, 51), (120, false, 53), (121, false, 21), (122, true, 20), (124, true, 10), (125, true, 10), (126, true, 10), (127, false, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse278_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf557 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse278)
    (cert := [(1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (7, true, 6), (8, true, 6), (15, true, 4), (16, true, 1), (22, true, 3), (23, true, 2), (24, true, 3), (26, true, 3), (28, true, 3), (32, true, 5), (36, true, 1), (37, true, 4), (40, true, 2), (41, true, 3), (44, true, 5), (45, true, 18), (46, true, 29), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 4), (55, true, 5), (57, true, 3), (59, true, 3), (60, true, 3), (64, true, 5), (68, true, 5), (70, true, 4), (71, true, 1), (73, true, 5), (74, true, 3), (76, true, 3), (78, true, 3), (81, true, 5), (84, true, 5), (86, true, 5), (88, true, 5), (90, true, 3), (91, true, 3), (92, true, 3), (95, true, 5), (97, true, 3), (98, true, 6), (100, true, 3), (101, true, 6), (103, true, 5), (105, true, 5), (107, true, 5), (109, true, 5), (110, true, 5), (112, true, 2), (113, true, 1), (114, true, 6), (115, true, 6), (116, true, 6), (117, true, 6), (119, false, 18), (120, false, 29), (121, false, 4), (122, true, 18), (124, true, 6), (125, true, 6), (126, true, 6), (127, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse278_subset r hr


end ProofLab.Erdos1011N41
