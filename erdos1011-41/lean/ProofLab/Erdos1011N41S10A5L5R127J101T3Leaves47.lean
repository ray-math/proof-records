import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse47

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf94 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1388, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1388, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse47)
    (cert := [(0, true, 8), (1, true, 10), (3, true, 10), (5, true, 10), (8, true, 10), (9, true, 10), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 4), (17, true, 8), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 12), (24, true, 5), (25, true, 2), (26, true, 5), (28, true, 5), (29, true, 2), (30, true, 2), (31, true, 12), (32, true, 2), (33, true, 2), (34, true, 12), (35, true, 2), (36, true, 12), (38, true, 12), (39, true, 50), (42, true, 10), (43, true, 10), (44, true, 2), (46, true, 10), (47, true, 2), (49, true, 2), (52, true, 2), (53, true, 12), (55, true, 5), (57, true, 2), (60, true, 5), (61, true, 5), (64, true, 2), (65, true, 2), (66, true, 12), (68, true, 2), (71, true, 2), (72, true, 12), (74, true, 2), (76, true, 12), (78, true, 8), (79, true, 4), (80, true, 5), (81, true, 2), (82, true, 5), (84, true, 5), (86, true, 2), (87, true, 2), (88, true, 12), (89, true, 2), (90, true, 2), (91, true, 12), (92, true, 2), (93, true, 12), (95, true, 12), (97, true, 2), (98, true, 5), (99, true, 5), (100, true, 5), (101, true, 2), (102, true, 6), (103, true, 6), (104, true, 5), (105, true, 5), (107, true, 5), (109, true, 5), (110, true, 10), (111, true, 2), (112, true, 12), (113, true, 12), (114, true, 2), (115, true, 12), (116, true, 12), (117, true, 12), (119, true, 2), (120, true, 3), (121, true, 10), (122, true, 10), (123, true, 10), (124, true, 10), (125, true, 10), (126, true, 10), (127, false, 78), (129, true, 10), (130, false, 112), (132, true, 10), (133, true, 10), (134, true, 20), (135, true, 10), (137, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse47_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf95 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1388, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1388, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse47)
    (cert := [(2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 5), (8, true, 10), (9, true, 10), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 2), (17, true, 9), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 11), (23, true, 5), (25, true, 1), (27, true, 5), (28, true, 5), (29, true, 1), (30, true, 1), (31, true, 11), (32, true, 1), (33, true, 1), (34, true, 11), (35, true, 1), (37, true, 11), (38, true, 11), (40, true, 10), (41, true, 40), (42, true, 10), (43, true, 10), (45, true, 1), (46, true, 5), (48, true, 1), (50, true, 1), (51, true, 1), (54, true, 11), (56, true, 5), (58, true, 1), (59, true, 5), (62, true, 5), (63, true, 1), (65, true, 1), (67, true, 11), (69, true, 1), (70, true, 1), (73, true, 11), (74, true, 1), (75, true, 4), (77, true, 7), (78, true, 11), (80, true, 5), (81, true, 1), (83, true, 5), (85, true, 5), (86, true, 1), (87, true, 1), (88, true, 11), (89, true, 1), (90, true, 1), (91, true, 11), (92, true, 1), (94, true, 11), (96, true, 11), (97, true, 1), (98, true, 5), (99, true, 5), (100, true, 5), (101, true, 1), (102, true, 8), (103, true, 3), (104, true, 5), (106, true, 5), (107, true, 5), (108, true, 5), (109, true, 10), (111, true, 1), (112, true, 11), (113, true, 11), (114, true, 1), (115, true, 11), (116, true, 11), (118, true, 11), (119, true, 1), (120, true, 4), (121, true, 10), (122, true, 10), (123, true, 9), (124, true, 10), (125, true, 10), (126, true, 10), (127, false, 108), (129, true, 10), (130, false, 52), (132, true, 10), (133, true, 10), (134, true, 20), (135, true, 5), (137, true, 10), (138, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse47_subset r hr


end ProofLab.Erdos1011N41
