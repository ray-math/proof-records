import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse144

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf288 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse144)
    (cert := [(0, true, 9), (1, true, 9), (3, true, 9), (7, true, 9), (8, true, 9), (9, true, 9), (10, true, 9), (18, true, 18), (23, true, 9), (24, true, 9), (25, true, 16), (26, true, 2), (30, true, 14), (31, true, 4), (32, true, 18), (36, true, 18), (40, true, 9), (41, true, 9), (43, true, 18), (44, true, 18), (46, true, 54), (47, true, 45), (52, true, 18), (54, true, 18), (56, true, 16), (58, true, 2), (59, true, 45), (65, true, 18), (70, true, 18), (72, true, 18), (74, true, 18), (75, true, 14), (76, true, 4), (78, true, 2), (79, true, 16), (80, true, 9), (81, true, 9), (84, true, 18), (88, true, 9), (89, true, 9), (91, true, 18), (92, true, 18), (96, true, 8), (97, true, 12), (98, true, 16), (101, true, 18), (105, true, 36), (106, true, 7), (107, true, 16), (108, true, 4), (109, true, 5), (110, true, 36), (113, true, 18), (115, true, 18), (117, true, 18), (119, true, 9), (120, true, 9), (121, true, 18), (123, true, 18), (124, true, 9), (127, true, 9), (130, true, 9), (131, true, 9), (132, true, 9), (134, true, 9), (135, false, 9), (137, false, 135), (138, true, 9), (139, false, 99), (142, true, 45), (143, false, 54), (145, false, 63)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse144_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf289 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1324, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse144)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 10), (5, true, 5), (6, true, 5), (7, true, 10), (8, true, 10), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 10), (15, true, 10), (16, true, 2), (17, true, 2), (18, true, 12), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 4), (24, true, 8), (27, true, 5), (28, true, 2), (29, true, 5), (33, true, 5), (34, true, 2), (35, true, 2), (36, true, 12), (37, true, 2), (38, true, 2), (39, true, 6), (40, true, 6), (42, true, 2), (43, true, 12), (44, true, 12), (45, true, 50), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 12), (53, true, 5), (55, true, 2), (57, true, 5), (60, true, 10), (61, true, 10), (62, true, 5), (63, true, 2), (64, true, 2), (66, true, 12), (67, true, 2), (68, true, 2), (69, true, 12), (71, true, 2), (73, true, 12), (74, true, 12), (75, true, 5), (77, true, 2), (78, true, 5), (80, true, 5), (82, true, 2), (83, true, 2), (84, true, 12), (85, true, 2), (86, true, 2), (87, true, 12), (90, true, 2), (91, true, 12), (92, true, 12), (93, true, 2), (94, true, 5), (95, true, 5), (97, true, 5), (99, true, 2), (100, true, 12), (102, true, 5), (103, true, 5), (104, true, 5), (111, true, 5), (112, true, 10), (114, true, 2), (115, true, 12), (116, true, 12), (118, true, 2), (120, true, 12), (121, true, 8), (122, true, 4), (123, true, 12), (125, true, 2), (126, true, 3), (127, true, 10), (128, true, 8), (129, true, 10), (130, true, 10), (131, true, 10), (132, true, 10), (133, true, 20), (134, true, 10), (137, false, 99), (138, true, 10), (139, false, 91), (140, false, 50), (145, true, 20), (146, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse144_subset r hr


end ProofLab.Erdos1011N41
