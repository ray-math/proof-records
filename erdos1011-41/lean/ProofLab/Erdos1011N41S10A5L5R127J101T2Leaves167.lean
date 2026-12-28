import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse167

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf334 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse167)
    (cert := [(0, true, 30), (2, true, 38), (4, true, 76), (5, true, 38), (6, true, 266), (7, true, 38), (11, true, 38), (12, true, 38), (13, true, 266), (14, true, 38), (15, true, 38), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 6), (22, true, 26), (23, true, 14), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 46), (30, true, 38), (31, true, 8), (33, true, 38), (34, true, 38), (35, true, 8), (36, true, 4), (37, true, 4), (38, true, 46), (41, true, 8), (42, true, 8), (43, true, 46), (45, true, 8), (47, true, 46), (49, true, 30), (50, true, 16), (51, true, 508), (52, true, 768), (53, true, 38), (54, true, 266), (55, true, 8), (56, true, 8), (57, true, 8), (58, true, 8), (59, true, 46), (60, true, 38), (61, true, 8), (62, true, 38), (65, true, 38), (66, true, 8), (67, true, 8), (68, true, 46), (69, true, 8), (70, true, 8), (71, true, 46), (72, true, 8), (73, true, 8), (75, true, 38), (76, true, 46), (77, true, 470), (81, true, 38), (82, true, 8), (83, true, 38), (85, true, 228), (87, true, 38), (88, true, 8), (89, true, 8), (90, true, 46), (91, true, 8), (92, true, 8), (93, true, 46), (94, true, 8), (95, true, 46), (97, true, 46), (98, true, 736), (99, true, 8), (100, true, 76), (101, true, 8), (102, true, 46), (103, true, 76), (106, true, 38), (107, true, 38), (108, true, 38), (111, true, 38), (112, true, 8), (113, true, 46), (116, true, 46), (117, true, 8), (118, true, 46), (121, true, 46), (122, true, 18), (123, true, 6), (124, true, 22), (126, true, 8), (127, true, 11), (130, true, 38), (131, true, 38), (133, true, 38), (134, true, 38), (135, true, 508), (137, false, 768), (141, true, 304), (142, true, 736), (143, false, 228), (144, false, 470)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse167_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf335 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse167)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 6), (8, true, 10), (9, true, 10), (10, true, 4), (11, true, 10), (14, true, 10), (15, true, 10), (21, true, 6), (29, true, 6), (30, true, 10), (32, true, 10), (34, true, 10), (39, true, 4), (40, true, 2), (44, true, 6), (46, true, 4), (48, true, 2), (49, true, 6), (52, true, 50), (53, true, 10), (54, true, 74), (59, true, 6), (60, true, 10), (63, true, 10), (64, true, 10), (68, true, 6), (71, true, 6), (74, true, 6), (76, true, 6), (78, true, 10), (79, true, 10), (80, true, 64), (84, true, 10), (86, true, 10), (90, true, 6), (93, true, 6), (96, true, 6), (97, true, 6), (98, true, 54), (100, true, 20), (102, true, 6), (103, true, 10), (104, true, 10), (105, true, 10), (109, true, 10), (110, true, 10), (111, true, 10), (114, true, 2), (115, true, 4), (116, true, 6), (119, true, 2), (120, true, 4), (121, true, 6), (125, true, 6), (127, true, 1), (128, true, 4), (129, true, 10), (130, true, 4), (131, true, 10), (132, true, 10), (133, true, 10), (134, true, 10), (137, false, 50), (141, true, 84), (142, true, 54), (144, true, 20), (145, false, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse167_subset r hr


end ProofLab.Erdos1011N41
