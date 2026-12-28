import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse94

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf188 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse94)
    (cert := [(0, true, 12), (1, true, 10), (2, true, 12), (3, true, 10), (4, true, 2), (6, true, 12), (10, true, 12), (12, true, 12), (13, true, 12), (14, true, 2), (21, true, 10), (22, true, 4), (29, true, 2), (31, true, 12), (33, true, 14), (40, true, 10), (41, true, 4), (50, true, 12), (52, true, 2), (53, true, 12), (59, true, 2), (60, true, 12), (63, true, 12), (66, true, 12), (68, true, 56), (75, true, 2), (76, true, 12), (86, true, 8), (87, true, 6), (91, true, 12), (93, true, 16), (96, true, 12), (97, true, 2), (99, true, 14), (103, true, 8), (106, true, 20), (108, true, 2), (109, true, 12), (110, true, 44), (114, true, 28), (115, true, 14), (118, true, 8), (119, true, 6), (122, true, 2), (124, true, 12), (127, true, 12), (128, true, 2), (130, true, 2), (131, true, 12), (137, true, 7), (141, true, 12), (142, true, 12), (143, true, 12), (145, true, 12), (149, true, 12), (150, true, 54), (151, false, 58)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse94_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf189 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1198, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1198, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse94)
    (cert := [(0, true, 19), (5, true, 19), (7, true, 11), (8, true, 18), (9, true, 1), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 18), (15, true, 1), (16, true, 18), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (23, true, 9), (24, true, 1), (25, true, 17), (26, true, 1), (27, true, 1), (28, true, 1), (30, true, 9), (32, true, 1), (33, true, 9), (34, true, 18), (35, true, 10), (36, true, 8), (37, true, 18), (38, true, 18), (39, true, 36), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 207), (51, true, 238), (54, true, 9), (55, true, 18), (56, true, 1), (57, true, 1), (58, true, 1), (61, true, 9), (62, true, 1), (63, true, 19), (64, true, 19), (65, true, 19), (67, true, 9), (69, true, 18), (70, true, 8), (71, true, 10), (72, true, 1), (73, true, 17), (74, true, 18), (75, true, 36), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (84, true, 1), (85, true, 189), (86, true, 9), (88, true, 18), (89, true, 18), (90, true, 10), (92, true, 1), (93, true, 16), (94, true, 18), (95, true, 18), (97, true, 36), (98, true, 9), (100, true, 1), (101, true, 1), (102, true, 1), (104, true, 1), (105, true, 18), (106, true, 8), (107, true, 1), (111, true, 2), (112, true, 184), (113, true, 19), (114, true, 8), (116, true, 18), (117, true, 18), (118, true, 36), (120, true, 6), (121, true, 12), (123, true, 36), (125, true, 17), (126, true, 1), (127, true, 36), (129, true, 36), (132, true, 1), (133, true, 1), (134, true, 1), (135, true, 1), (136, true, 1), (138, true, 9), (139, true, 19), (140, true, 19), (141, true, 8), (142, true, 19), (143, true, 18), (144, true, 1), (145, true, 57), (149, true, 207), (151, true, 177), (153, false, 189), (154, false, 238)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse94_subset r hr


end ProofLab.Erdos1011N41
