import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse133

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf266 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse133)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (11, true, 22), (14, true, 22), (16, true, 4), (17, true, 10), (18, true, 6), (19, true, 8), (20, true, 11), (23, true, 11), (25, true, 11), (26, true, 4), (27, true, 10), (29, true, 14), (32, true, 6), (33, true, 8), (35, true, 14), (38, true, 118), (42, true, 22), (43, true, 22), (44, true, 22), (45, true, 22), (46, true, 22), (48, true, 14), (50, true, 22), (51, true, 11), (52, true, 22), (53, true, 22), (54, true, 11), (56, true, 11), (57, true, 11), (60, true, 14), (62, true, 14), (64, true, 14), (66, true, 2), (67, true, 12), (68, true, 11), (70, true, 11), (71, true, 11), (73, true, 22), (74, true, 11), (75, true, 22), (76, true, 14), (79, true, 14), (81, true, 14), (83, true, 14), (85, true, 11), (86, true, 11), (87, true, 11), (89, true, 14), (90, true, 11), (91, true, 11), (92, true, 11), (94, true, 11), (96, true, 11), (97, true, 11), (102, true, 14), (103, true, 8), (104, true, 6), (107, true, 14), (109, true, 14), (111, true, 14), (115, true, 3), (116, true, 8), (117, true, 22), (119, true, 22), (120, true, 22), (121, true, 22), (122, true, 22), (123, false, 118), (127, true, 22), (130, true, 11), (132, true, 55), (134, true, 44), (135, true, 22), (136, true, 22), (137, true, 22), (138, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse133_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf267 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse133)
    (cert := [(3, true, 41), (4, true, 99), (5, true, 99), (6, true, 35), (7, true, 99), (8, true, 16), (9, true, 99), (10, true, 83), (11, true, 99), (12, true, 76), (13, true, 99), (14, true, 99), (15, true, 23), (17, true, 32), (19, true, 32), (20, true, 99), (21, true, 23), (22, true, 23), (23, true, 99), (24, true, 99), (25, true, 23), (28, true, 32), (29, true, 3), (30, true, 29), (31, true, 32), (34, true, 23), (36, true, 3), (37, true, 6), (39, true, 99), (40, true, 831), (41, true, 389), (47, true, 16), (49, true, 32), (51, true, 122), (55, true, 122), (58, true, 92), (59, true, 30), (61, true, 32), (63, true, 32), (65, true, 32), (66, true, 32), (69, true, 122), (70, true, 122), (71, true, 23), (72, true, 99), (77, true, 32), (78, true, 26), (80, true, 6), (82, true, 32), (84, true, 32), (87, true, 244), (88, true, 32), (91, true, 244), (93, true, 122), (95, true, 76), (97, true, 99), (98, true, 69), (99, true, 83), (100, true, 39), (101, true, 32), (105, true, 32), (106, true, 32), (108, true, 32), (110, true, 3), (112, true, 29), (113, true, 32), (114, true, 29), (117, true, 99), (118, true, 99), (119, true, 99), (120, true, 99), (121, true, 99), (122, true, 99), (123, true, 99), (124, false, 831), (129, false, 16), (134, false, 389)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse133_subset r hr


end ProofLab.Erdos1011N41
