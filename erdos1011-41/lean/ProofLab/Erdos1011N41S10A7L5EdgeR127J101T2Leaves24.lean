import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse24)
    (cert := [(2, true, 1), (3, true, 1), (5, true, 1), (6, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (20, true, 5), (37, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (43, true, 2), (50, true, 2), (53, true, 14), (55, true, 5), (61, true, 2), (62, true, 13), (64, true, 2), (66, true, 5), (75, true, 2), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (82, true, 1), (83, true, 1), (90, true, 1), (92, true, 1), (96, true, 4), (101, true, 4), (103, true, 2), (104, true, 4), (110, true, 2), (115, true, 2), (118, true, 1), (119, true, 1), (120, true, 2), (122, true, 4), (125, true, 1), (127, true, 1), (130, true, 1), (131, true, 1), (134, false, 13), (135, true, 19), (138, false, 2), (140, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse24_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse24)
    (cert := [(0, true, 19), (1, true, 16), (4, true, 19), (7, true, 16), (8, true, 16), (10, true, 3), (12, true, 19), (13, true, 19), (14, true, 19), (15, true, 19), (16, true, 19), (17, true, 19), (18, true, 424), (19, true, 19), (20, true, 187), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 16), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 16), (36, true, 3), (38, true, 8), (41, true, 8), (42, true, 3), (43, true, 8), (44, true, 16), (45, true, 3), (46, true, 16), (47, true, 3), (48, true, 16), (49, true, 16), (50, true, 32), (51, true, 3), (52, true, 3), (53, true, 184), (54, true, 19), (55, true, 9), (56, true, 405), (57, true, 3), (58, true, 16), (59, true, 3), (60, true, 8), (62, true, 168), (63, true, 8), (65, true, 3), (67, true, 8), (68, true, 16), (69, true, 3), (70, true, 16), (71, true, 3), (72, true, 16), (73, true, 16), (74, true, 32), (76, true, 3), (77, true, 8), (79, true, 8), (81, true, 3), (82, true, 8), (84, true, 16), (85, true, 3), (86, true, 16), (87, true, 3), (88, true, 16), (89, true, 16), (91, true, 32), (93, true, 3), (94, true, 8), (95, true, 16), (97, true, 16), (98, true, 8), (99, true, 8), (100, true, 8), (102, true, 3), (104, true, 3), (105, true, 11), (106, true, 10), (107, true, 16), (108, true, 16), (109, true, 32), (111, true, 3), (112, true, 16), (113, true, 16), (114, true, 32), (116, true, 3), (117, true, 16), (119, true, 32), (120, true, 32), (121, true, 48), (123, true, 11), (124, true, 8), (126, true, 8), (128, true, 421), (129, true, 16), (130, true, 16), (131, true, 16), (132, true, 3), (133, false, 3), (134, false, 168), (135, true, 212), (141, false, 405)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse24_subset r hr


end ProofLab.Erdos1011N41
