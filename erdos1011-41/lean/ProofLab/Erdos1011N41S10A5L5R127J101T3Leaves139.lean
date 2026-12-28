import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse139

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf278 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse139)
    (cert := [(1, true, 2), (3, true, 48), (4, true, 48), (5, true, 50), (6, true, 50), (7, true, 50), (8, true, 50), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 52), (15, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (20, true, 52), (21, true, 50), (23, true, 2), (25, true, 50), (26, true, 50), (28, true, 2), (30, true, 2), (31, true, 52), (34, true, 2), (35, true, 2), (37, true, 48), (38, true, 4), (39, true, 2), (40, true, 52), (42, true, 52), (44, true, 150), (45, true, 50), (46, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (52, true, 14), (53, true, 38), (56, true, 50), (58, true, 2), (59, true, 50), (61, true, 100), (64, true, 2), (65, true, 2), (66, true, 52), (68, true, 2), (70, true, 2), (72, true, 20), (74, true, 32), (75, true, 2), (76, true, 52), (77, true, 52), (78, true, 50), (80, true, 2), (81, true, 50), (84, true, 50), (85, true, 2), (86, true, 2), (87, true, 52), (88, true, 2), (89, true, 2), (91, true, 4), (92, true, 48), (93, true, 2), (94, true, 52), (95, true, 52), (97, true, 2), (99, true, 50), (100, true, 50), (102, true, 2), (103, true, 6), (104, true, 46), (107, true, 100), (108, true, 50), (110, true, 100), (112, true, 50), (113, true, 2), (114, true, 52), (115, true, 52), (116, true, 2), (118, true, 40), (120, true, 12), (122, true, 42), (123, true, 10), (124, true, 52), (125, true, 2), (126, true, 23), (127, true, 50), (128, true, 50), (129, true, 50), (131, true, 50), (132, true, 50), (133, true, 50), (136, false, 490), (137, false, 170), (138, true, 50), (139, true, 50), (140, true, 150), (142, false, 150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse139_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf279 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse139)
    (cert := [(0, true, 48), (1, true, 50), (2, true, 50), (6, true, 50), (7, true, 50), (8, true, 50), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 52), (15, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 52), (22, true, 50), (24, true, 2), (25, true, 50), (27, true, 50), (29, true, 2), (30, true, 2), (32, true, 52), (33, true, 2), (35, true, 2), (36, true, 10), (38, true, 42), (39, true, 2), (41, true, 52), (43, true, 52), (45, true, 50), (46, true, 2), (47, true, 2), (49, true, 2), (51, true, 2), (53, true, 16), (54, true, 36), (55, true, 50), (57, true, 2), (60, true, 50), (62, true, 50), (63, true, 150), (64, true, 2), (65, true, 2), (66, true, 52), (67, true, 2), (69, true, 2), (71, true, 22), (73, true, 30), (75, true, 2), (76, true, 52), (77, true, 52), (78, true, 50), (79, true, 2), (82, true, 50), (83, true, 100), (85, true, 2), (86, true, 2), (87, true, 52), (88, true, 2), (89, true, 2), (90, true, 46), (92, true, 6), (93, true, 2), (94, true, 52), (95, true, 52), (96, true, 2), (98, true, 50), (101, true, 50), (102, true, 2), (103, true, 8), (104, true, 44), (105, true, 50), (106, true, 50), (109, true, 50), (111, true, 100), (112, true, 50), (113, true, 2), (114, true, 52), (115, true, 52), (117, true, 2), (119, true, 50), (121, true, 2), (122, true, 2), (123, true, 50), (124, true, 52), (125, true, 2), (126, true, 23), (127, true, 50), (129, true, 50), (130, true, 50), (131, true, 50), (132, true, 50), (133, true, 50), (136, false, 332), (137, false, 328), (138, true, 50), (139, true, 50), (142, true, 150), (143, false, 150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse139_subset r hr


end ProofLab.Erdos1011N41
