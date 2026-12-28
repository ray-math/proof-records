import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse268

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf536 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1254, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1254, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse268)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (6, true, 18), (7, true, 9), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 9), (12, true, 18), (18, true, 9), (24, true, 9), (25, true, 16), (26, true, 2), (30, true, 18), (31, true, 18), (35, true, 9), (40, true, 9), (42, true, 9), (43, true, 9), (44, true, 18), (46, true, 108), (52, true, 9), (54, true, 18), (56, true, 18), (57, true, 18), (60, true, 9), (64, true, 9), (66, true, 9), (67, true, 9), (68, true, 18), (71, true, 18), (72, true, 2), (73, true, 16), (76, true, 9), (81, true, 9), (83, true, 9), (86, true, 9), (90, true, 4), (92, true, 20), (93, true, 6), (94, true, 2), (95, true, 4), (97, true, 9), (101, true, 36), (102, true, 18), (103, true, 2), (104, true, 20), (105, true, 14), (107, true, 2), (108, true, 20), (110, true, 9), (111, true, 9), (113, true, 9), (116, true, 9), (118, true, 9), (119, true, 9), (122, true, 18), (124, true, 18), (125, true, 18), (126, true, 18), (127, true, 18), (129, false, 27), (131, false, 81), (132, true, 18), (137, true, 18), (138, false, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse268_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf537 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1254, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1254, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse268)
    (cert := [(0, true, 32), (1, true, 38), (2, true, 38), (4, true, 6), (5, true, 38), (6, true, 38), (9, true, 38), (10, true, 38), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 44), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 12), (24, true, 32), (27, true, 19), (28, true, 6), (29, true, 19), (32, true, 19), (33, true, 6), (34, true, 6), (35, true, 44), (36, true, 6), (37, true, 6), (38, true, 18), (39, true, 26), (41, true, 6), (42, true, 44), (43, true, 44), (44, true, 38), (45, true, 324), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 44), (53, true, 19), (55, true, 6), (56, true, 19), (57, true, 19), (58, true, 6), (59, true, 6), (60, true, 44), (61, true, 6), (62, true, 6), (63, true, 44), (65, true, 6), (66, true, 44), (67, true, 44), (68, true, 19), (69, true, 6), (70, true, 19), (72, true, 19), (74, true, 6), (75, true, 6), (77, true, 44), (78, true, 6), (79, true, 6), (80, true, 44), (82, true, 6), (83, true, 8), (84, true, 32), (85, true, 4), (87, true, 44), (88, true, 38), (89, true, 6), (91, true, 19), (92, true, 19), (93, true, 19), (96, true, 6), (98, true, 44), (99, true, 19), (100, true, 19), (101, true, 19), (104, true, 19), (106, true, 38), (109, true, 6), (110, true, 44), (111, true, 44), (112, true, 6), (113, true, 2), (114, true, 32), (115, true, 10), (117, true, 44), (118, true, 44), (120, true, 6), (121, true, 13), (122, true, 38), (123, true, 38), (124, true, 32), (125, true, 38), (126, true, 38), (127, true, 38), (128, true, 38), (130, true, 38), (131, false, 500), (132, true, 38), (135, true, 38), (137, true, 38), (139, false, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse268_subset r hr


end ProofLab.Erdos1011N41
