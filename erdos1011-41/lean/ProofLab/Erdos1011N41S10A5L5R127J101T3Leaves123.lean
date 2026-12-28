import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse123

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf246 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse123)
    (cert := [(0, true, 30), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 38), (8, true, 38), (9, true, 38), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 18), (16, true, 28), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 46), (24, true, 19), (25, true, 8), (26, true, 19), (29, true, 19), (30, true, 8), (31, true, 4), (32, true, 4), (33, true, 30), (34, true, 16), (35, true, 8), (36, true, 8), (37, true, 46), (38, true, 8), (39, true, 46), (40, true, 46), (41, true, 38), (42, true, 19), (43, true, 356), (46, true, 19), (47, true, 8), (48, true, 8), (49, true, 8), (50, true, 8), (51, true, 46), (53, true, 19), (55, true, 8), (56, true, 19), (58, true, 38), (60, true, 8), (61, true, 8), (64, true, 46), (66, true, 8), (67, true, 8), (68, true, 46), (70, true, 8), (71, true, 30), (72, true, 2), (73, true, 14), (74, true, 46), (78, true, 19), (79, true, 8), (80, true, 19), (81, true, 38), (84, true, 8), (85, true, 8), (87, true, 46), (89, true, 8), (90, true, 8), (91, true, 46), (92, true, 8), (93, true, 46), (94, true, 46), (95, true, 8), (96, true, 19), (97, true, 19), (100, true, 19), (101, true, 8), (103, true, 46), (104, true, 38), (105, true, 19), (109, true, 19), (111, true, 38), (114, true, 8), (116, true, 14), (117, true, 2), (118, true, 30), (119, true, 46), (121, true, 8), (122, true, 46), (123, true, 46), (124, true, 46), (127, true, 8), (128, true, 11), (129, true, 38), (130, true, 38), (131, true, 38), (132, true, 38), (133, true, 38), (134, false, 540), (135, true, 38), (136, true, 38), (137, true, 38), (138, true, 38), (139, true, 19), (140, true, 19), (141, true, 19), (143, true, 19), (144, false, 356)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse123_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf247 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse123)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (5, true, 198), (6, true, 126), (7, true, 72), (8, true, 198), (9, true, 198), (15, true, 54), (16, true, 72), (21, true, 126), (22, true, 176), (23, true, 22), (26, true, 72), (27, true, 126), (28, true, 198), (33, true, 126), (37, true, 126), (39, true, 126), (40, true, 126), (41, true, 198), (44, true, 198), (45, true, 792), (52, true, 126), (54, true, 198), (57, true, 198), (59, true, 198), (62, true, 90), (63, true, 18), (65, true, 18), (69, true, 126), (73, true, 126), (75, true, 54), (76, true, 72), (77, true, 198), (80, true, 198), (82, true, 22), (83, true, 176), (86, true, 54), (88, true, 72), (91, true, 126), (93, true, 126), (94, true, 126), (96, true, 44), (97, true, 220), (98, true, 66), (99, true, 22), (100, true, 44), (102, true, 126), (105, true, 396), (106, true, 198), (107, true, 22), (108, true, 220), (110, true, 154), (112, true, 22), (113, true, 220), (115, true, 108), (116, true, 18), (120, true, 126), (122, true, 126), (123, true, 126), (124, true, 126), (125, true, 27), (126, true, 72), (129, true, 198), (131, true, 198), (132, true, 198), (133, true, 198), (134, false, 1062), (135, true, 198), (136, true, 198), (138, true, 198), (144, true, 198), (145, false, 792)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse123_subset r hr


end ProofLab.Erdos1011N41
