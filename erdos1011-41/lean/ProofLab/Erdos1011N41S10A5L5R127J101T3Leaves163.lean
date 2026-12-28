import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse163

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf326 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse163)
    (cert := [(1, true, 240), (2, true, 240), (3, true, 240), (5, true, 240), (6, true, 240), (7, true, 240), (8, true, 30), (10, true, 58), (11, true, 58), (13, true, 58), (15, true, 58), (16, true, 58), (18, true, 146), (19, true, 182), (20, true, 58), (21, true, 58), (22, true, 58), (23, true, 58), (24, true, 328), (26, true, 30), (27, true, 240), (28, true, 58), (29, true, 240), (30, true, 30), (32, true, 270), (34, true, 58), (35, true, 58), (36, true, 328), (37, true, 58), (38, true, 36), (39, true, 22), (40, true, 66), (41, true, 44), (43, true, 218), (44, true, 58), (45, true, 328), (46, true, 328), (47, true, 780), (48, true, 58), (49, true, 1420), (50, true, 58), (51, true, 58), (52, true, 58), (53, true, 328), (55, true, 240), (56, true, 30), (57, true, 58), (60, true, 180), (61, true, 90), (62, true, 570), (65, true, 58), (66, true, 58), (67, true, 328), (68, true, 58), (69, true, 58), (70, true, 328), (71, true, 58), (72, true, 328), (73, true, 328), (74, true, 30), (75, true, 240), (76, true, 22), (77, true, 36), (78, true, 210), (79, true, 60), (81, true, 240), (82, true, 30), (83, true, 58), (84, true, 58), (85, true, 328), (87, true, 58), (88, true, 58), (89, true, 328), (90, true, 58), (91, true, 328), (93, true, 328), (95, true, 58), (97, true, 210), (98, true, 180), (100, true, 150), (103, true, 58), (104, true, 182), (106, true, 146), (107, true, 540), (109, true, 240), (110, true, 30), (112, true, 540), (114, true, 270), (115, true, 58), (117, true, 328), (118, true, 328), (119, true, 58), (120, true, 328), (121, true, 328), (122, true, 328), (123, true, 58), (124, true, 77), (125, true, 240), (128, true, 240), (129, true, 182), (130, true, 240), (131, true, 240), (132, false, 30), (134, true, 240), (135, false, 2848), (136, false, 2192), (137, false, 1420), (138, true, 780), (139, false, 840)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse163_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf327 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse163)
    (cert := [(0, true, 240), (1, true, 58), (2, true, 240), (4, true, 182), (5, true, 240), (6, true, 240), (7, true, 240), (8, true, 30), (9, true, 58), (11, true, 36), (12, true, 22), (13, true, 58), (14, true, 58), (16, true, 58), (17, true, 88), (19, true, 240), (20, true, 58), (21, true, 58), (22, true, 58), (23, true, 58), (24, true, 328), (25, true, 30), (26, true, 240), (28, true, 58), (29, true, 180), (31, true, 90), (33, true, 270), (34, true, 58), (35, true, 58), (36, true, 328), (37, true, 58), (38, true, 58), (41, true, 66), (42, true, 22), (43, true, 240), (44, true, 58), (45, true, 328), (46, true, 328), (48, true, 58), (49, true, 1420), (50, true, 58), (51, true, 58), (52, true, 58), (53, true, 328), (54, true, 30), (55, true, 240), (58, true, 58), (59, true, 60), (60, true, 210), (63, true, 240), (64, true, 810), (65, true, 58), (66, true, 58), (67, true, 328), (68, true, 58), (69, true, 58), (70, true, 328), (71, true, 58), (72, true, 328), (73, true, 328), (75, true, 270), (77, true, 58), (78, true, 240), (79, true, 30), (80, true, 570), (83, true, 58), (84, true, 58), (86, true, 328), (87, true, 58), (88, true, 58), (89, true, 328), (90, true, 58), (92, true, 328), (94, true, 328), (96, true, 58), (97, true, 180), (99, true, 150), (101, true, 210), (102, true, 58), (104, true, 182), (105, true, 22), (106, true, 124), (107, true, 240), (108, true, 300), (109, true, 240), (111, true, 30), (113, true, 540), (114, true, 270), (115, true, 58), (116, true, 328), (118, true, 328), (119, true, 58), (120, true, 328), (121, true, 328), (122, true, 328), (123, true, 58), (124, true, 77), (126, true, 182), (127, true, 240), (129, true, 240), (130, true, 240), (131, true, 240), (132, false, 30), (134, true, 240), (135, false, 2192), (136, false, 2848), (137, false, 1420), (139, true, 780), (140, false, 840)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse163_subset r hr


end ProofLab.Erdos1011N41
