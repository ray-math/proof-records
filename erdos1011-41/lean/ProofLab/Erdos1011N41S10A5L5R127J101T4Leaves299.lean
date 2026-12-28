import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse299

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf598 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse299)
    (cert := [(0, true, 7), (4, true, 7), (5, true, 7), (6, true, 7), (7, true, 7), (8, true, 7), (9, true, 1), (15, true, 2), (16, true, 6), (21, true, 1), (22, true, 7), (23, true, 8), (25, true, 8), (26, true, 7), (27, true, 1), (31, true, 5), (32, true, 3), (35, true, 1), (36, true, 7), (38, true, 7), (39, true, 1), (40, true, 3), (41, true, 5), (42, true, 65), (43, true, 33), (44, true, 27), (46, true, 7), (49, true, 7), (51, true, 7), (54, true, 8), (55, true, 8), (58, true, 8), (59, true, 8), (63, true, 8), (66, true, 8), (68, true, 8), (69, true, 8), (70, true, 8), (73, true, 1), (74, true, 1), (75, true, 6), (77, true, 8), (80, true, 8), (83, true, 8), (85, true, 8), (86, true, 8), (88, true, 1), (89, true, 9), (90, true, 6), (92, true, 8), (93, true, 9), (94, true, 3), (95, true, 1), (96, true, 3), (97, true, 2), (98, true, 9), (99, true, 1), (102, true, 16), (103, true, 6), (104, true, 2), (106, true, 8), (107, true, 8), (109, true, 8), (110, true, 8), (111, true, 7), (112, true, 1), (113, true, 4), (116, true, 7), (117, true, 7), (118, true, 7), (119, true, 7), (122, false, 65), (123, false, 33), (124, true, 7), (126, true, 14), (127, false, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse299_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf599 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse299)
    (cert := [(0, true, 50), (1, true, 50), (2, true, 2), (3, true, 50), (5, true, 48), (6, true, 50), (7, true, 50), (8, true, 50), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 14), (16, true, 38), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 6), (22, true, 46), (23, true, 25), (24, true, 2), (25, true, 25), (28, true, 25), (29, true, 2), (30, true, 2), (31, true, 38), (32, true, 14), (33, true, 2), (34, true, 2), (35, true, 4), (36, true, 48), (37, true, 2), (38, true, 50), (39, true, 2), (40, true, 28), (41, true, 24), (42, true, 484), (43, true, 226), (45, true, 50), (46, true, 50), (47, true, 2), (48, true, 2), (49, true, 50), (50, true, 50), (51, true, 50), (52, true, 2), (53, true, 2), (54, true, 52), (55, true, 25), (56, true, 2), (57, true, 25), (60, true, 25), (61, true, 2), (62, true, 2), (63, true, 52), (64, true, 2), (65, true, 2), (66, true, 52), (67, true, 2), (68, true, 52), (69, true, 52), (71, true, 25), (72, true, 2), (73, true, 25), (76, true, 25), (78, true, 2), (79, true, 2), (80, true, 52), (81, true, 2), (82, true, 2), (83, true, 52), (84, true, 2), (85, true, 52), (86, true, 52), (87, true, 2), (88, true, 25), (89, true, 50), (91, true, 2), (92, true, 52), (93, true, 25), (94, true, 25), (96, true, 25), (100, true, 50), (101, true, 25), (105, true, 2), (106, true, 52), (107, true, 52), (108, true, 2), (109, true, 52), (110, true, 52), (111, true, 44), (112, true, 8), (114, true, 2), (115, true, 23), (116, true, 48), (117, true, 50), (118, true, 50), (119, true, 50), (120, true, 50), (122, false, 484), (123, false, 226), (124, true, 50), (126, true, 150), (127, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse299_subset r hr


end ProofLab.Erdos1011N41
