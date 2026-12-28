import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse269

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf538 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse269)
    (cert := [(1, true, 3), (3, true, 3), (5, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 1), (12, true, 3), (14, true, 1), (16, true, 1), (17, true, 2), (18, true, 1), (19, true, 3), (20, true, 1), (23, true, 4), (26, true, 4), (28, true, 3), (29, true, 1), (32, true, 2), (33, true, 2), (35, true, 2), (36, true, 2), (37, true, 1), (38, true, 3), (40, true, 17), (41, true, 29), (43, true, 5), (44, true, 3), (45, true, 4), (46, true, 1), (47, true, 3), (48, true, 1), (49, true, 3), (51, true, 2), (52, true, 2), (53, true, 21), (54, true, 3), (55, true, 1), (56, true, 4), (58, true, 4), (59, true, 4), (61, true, 4), (63, true, 4), (64, true, 3), (65, true, 1), (67, true, 4), (68, true, 4), (71, true, 4), (72, true, 4), (74, true, 4), (76, true, 18), (78, true, 8), (80, true, 4), (84, true, 4), (85, true, 4), (90, true, 4), (91, true, 2), (92, true, 2), (93, true, 4), (94, true, 3), (95, true, 1), (97, true, 4), (99, true, 4), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 2), (105, true, 3), (106, true, 3), (108, true, 3), (109, true, 3), (111, false, 17), (112, false, 29), (113, false, 5), (115, true, 3), (118, true, 25), (119, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse269_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf539 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse269)
    (cert := [(0, true, 36), (2, true, 36), (4, true, 36), (6, true, 36), (8, true, 36), (9, true, 36), (10, true, 36), (11, true, 90), (12, true, 36), (13, true, 36), (14, true, 18), (15, true, 36), (18, true, 126), (19, true, 76), (20, true, 50), (21, true, 104), (22, true, 22), (24, true, 36), (25, true, 36), (26, true, 54), (27, true, 36), (29, true, 36), (30, true, 18), (31, true, 36), (34, true, 126), (36, true, 126), (39, true, 126), (40, true, 90), (41, true, 594), (42, true, 558), (43, true, 1098), (44, true, 504), (45, true, 126), (46, true, 104), (47, true, 22), (49, true, 22), (50, true, 104), (55, true, 126), (57, true, 126), (58, true, 126), (60, true, 126), (62, true, 126), (63, true, 126), (65, true, 126), (66, true, 126), (69, true, 126), (70, true, 468), (71, true, 126), (73, true, 126), (75, true, 126), (77, true, 20), (79, true, 232), (81, true, 126), (82, true, 82), (83, true, 82), (85, true, 88), (86, true, 68), (87, true, 104), (88, true, 28), (89, true, 62), (92, true, 252), (94, true, 36), (96, true, 90), (98, true, 126), (99, true, 126), (100, true, 126), (101, true, 126), (102, true, 126), (103, true, 63), (104, true, 36), (107, true, 36), (108, true, 36), (111, false, 90), (112, false, 594), (113, false, 1098), (115, true, 504), (117, false, 468), (120, false, 558)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse269_subset r hr


end ProofLab.Erdos1011N41
