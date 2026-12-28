import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse422

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf844 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse422)
    (cert := [(0, true, 20), (1, true, 7), (2, true, 7), (3, true, 20), (4, true, 13), (5, true, 20), (6, true, 13), (7, true, 20), (8, true, 20), (10, true, 7), (12, true, 7), (14, true, 7), (15, true, 13), (16, true, 20), (17, true, 4), (18, true, 16), (19, true, 7), (22, true, 7), (23, true, 6), (24, true, 1), (28, true, 5), (29, true, 2), (32, true, 113), (34, true, 20), (35, true, 20), (36, true, 20), (39, true, 20), (40, true, 20), (42, true, 7), (44, true, 20), (45, true, 20), (47, true, 20), (49, true, 7), (50, true, 7), (52, true, 7), (54, true, 7), (56, true, 20), (58, true, 12), (59, true, 8), (60, true, 4), (61, true, 16), (62, true, 6), (63, true, 1), (64, true, 7), (66, true, 7), (68, true, 6), (69, true, 1), (73, true, 40), (75, true, 7), (79, true, 8), (80, true, 8), (81, true, 24), (82, true, 20), (83, true, 4), (85, true, 20), (86, true, 24), (88, true, 20), (89, true, 7), (92, true, 7), (93, true, 7), (95, true, 6), (96, true, 1), (98, true, 3), (99, true, 4), (101, true, 7), (102, true, 3), (105, true, 20), (106, true, 13), (107, true, 20), (108, true, 20), (109, true, 20), (110, true, 20), (113, true, 40), (114, true, 20), (116, true, 20), (117, true, 20), (119, false, 113)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse422_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf845 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse422)
    (cert := [(0, true, 22), (1, true, 22), (3, true, 22), (5, true, 22), (7, true, 22), (8, true, 22), (9, true, 12), (11, true, 4), (13, true, 16), (15, true, 11), (16, true, 11), (18, true, 11), (19, true, 12), (20, true, 4), (21, true, 16), (25, true, 2), (26, true, 14), (27, true, 6), (30, true, 4), (31, true, 6), (33, true, 22), (34, true, 22), (35, true, 22), (36, true, 22), (37, true, 22), (38, true, 22), (39, true, 22), (40, true, 22), (41, true, 138), (42, true, 16), (43, true, 11), (46, true, 11), (47, true, 11), (48, true, 10), (49, true, 6), (51, true, 16), (53, true, 16), (55, true, 16), (57, true, 11), (59, true, 11), (60, true, 11), (63, true, 16), (65, true, 16), (67, true, 16), (70, true, 16), (71, true, 11), (72, true, 11), (74, true, 11), (76, true, 6), (77, true, 10), (78, true, 11), (79, true, 22), (84, true, 11), (85, true, 11), (87, true, 11), (90, true, 16), (91, true, 16), (94, true, 16), (97, true, 16), (100, true, 16), (103, true, 5), (104, true, 6), (105, true, 22), (107, true, 22), (108, true, 22), (109, true, 22), (110, true, 22), (113, true, 66), (114, true, 22), (116, true, 22), (117, true, 22), (118, true, 22), (119, true, 22), (121, false, 138)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse422_subset r hr


end ProofLab.Erdos1011N41
