import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse152

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf304 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse152)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 15), (7, true, 30), (10, true, 15), (11, true, 30), (12, true, 30), (15, true, 4), (16, true, 4), (17, true, 4), (19, true, 4), (20, true, 4), (21, true, 34), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 22), (27, true, 12), (29, true, 15), (30, true, 4), (32, true, 15), (33, true, 15), (35, true, 4), (36, true, 4), (37, true, 34), (38, true, 4), (39, true, 4), (41, true, 18), (42, true, 6), (43, true, 10), (44, true, 4), (45, true, 34), (46, true, 34), (47, true, 160), (49, true, 4), (51, true, 4), (53, true, 4), (54, true, 4), (55, true, 34), (56, true, 30), (57, true, 30), (58, true, 30), (59, true, 15), (61, true, 4), (63, true, 15), (64, true, 15), (66, true, 4), (67, true, 4), (69, true, 34), (70, true, 4), (72, true, 4), (74, true, 34), (77, true, 4), (79, true, 34), (81, true, 34), (82, true, 15), (84, true, 4), (86, true, 15), (87, true, 15), (89, true, 4), (90, true, 4), (91, true, 34), (92, true, 4), (93, true, 4), (95, true, 34), (97, true, 4), (98, true, 34), (99, true, 34), (100, true, 4), (101, true, 30), (102, true, 15), (104, true, 4), (107, true, 34), (108, true, 15), (109, true, 30), (112, true, 15), (113, true, 30), (114, true, 4), (116, true, 34), (117, true, 34), (119, true, 4), (120, true, 12), (121, true, 22), (122, true, 34), (124, true, 34), (125, true, 4), (126, true, 11), (127, true, 30), (129, true, 30), (130, true, 30), (131, true, 26), (132, true, 30), (133, true, 30), (136, false, 228), (137, true, 30), (138, false, 282), (140, true, 90), (141, false, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse152_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf305 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse152)
    (cert := [(1, true, 30), (2, true, 15), (5, true, 15), (6, true, 15), (7, true, 30), (8, true, 15), (9, true, 30), (11, true, 30), (12, true, 15), (13, true, 15), (14, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 32), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 26), (27, true, 6), (28, true, 15), (31, true, 2), (32, true, 15), (34, true, 15), (35, true, 2), (36, true, 2), (37, true, 32), (38, true, 2), (40, true, 2), (42, true, 8), (43, true, 24), (44, true, 2), (45, true, 32), (46, true, 32), (48, true, 30), (49, true, 2), (50, true, 140), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 32), (56, true, 30), (57, true, 30), (58, true, 30), (59, true, 15), (60, true, 2), (62, true, 15), (64, true, 15), (65, true, 2), (67, true, 2), (68, true, 32), (71, true, 2), (73, true, 2), (75, true, 32), (76, true, 2), (78, true, 32), (80, true, 32), (82, true, 15), (83, true, 2), (85, true, 15), (88, true, 15), (89, true, 2), (90, true, 2), (91, true, 32), (92, true, 2), (94, true, 2), (96, true, 32), (97, true, 2), (98, true, 32), (99, true, 32), (100, true, 2), (101, true, 15), (102, true, 30), (103, true, 2), (105, true, 28), (106, true, 4), (109, true, 30), (110, true, 15), (111, true, 15), (112, true, 15), (113, true, 15), (114, true, 2), (115, true, 32), (118, true, 32), (119, true, 2), (121, true, 32), (123, true, 32), (124, true, 32), (125, true, 2), (126, true, 13), (127, true, 30), (128, true, 30), (129, true, 30), (130, true, 28), (131, true, 30), (132, true, 30), (133, true, 30), (136, false, 304), (137, true, 30), (138, false, 146), (140, true, 90), (141, true, 30), (142, false, 140)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse152_subset r hr


end ProofLab.Erdos1011N41
