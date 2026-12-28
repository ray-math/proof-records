import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse93

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf186 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse93)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (12, true, 16), (13, true, 2), (16, true, 2), (23, true, 1), (24, true, 2), (28, true, 1), (32, true, 1), (33, true, 2), (35, true, 2), (37, true, 2), (38, true, 2), (40, true, 4), (50, true, 2), (51, true, 14), (52, true, 13), (53, true, 16), (55, true, 14), (56, true, 34), (59, true, 1), (61, true, 2), (66, true, 1), (68, true, 2), (69, true, 1), (70, true, 2), (72, true, 1), (73, true, 2), (76, true, 2), (78, true, 2), (79, true, 2), (80, true, 4), (94, true, 1), (95, true, 2), (97, true, 2), (98, true, 2), (99, true, 1), (100, true, 2), (101, true, 2), (102, true, 4), (106, true, 1), (112, true, 2), (113, true, 1), (117, true, 1), (119, true, 2), (120, true, 1), (122, true, 2), (123, true, 2), (124, true, 4), (128, true, 2), (130, true, 4), (133, true, 2), (135, true, 4), (138, true, 2), (139, true, 2), (147, true, 1), (150, true, 16), (151, true, 2), (153, true, 5), (155, false, 14), (157, false, 34), (158, true, 45)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse93_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf187 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse93)
    (cert := [(0, true, 38), (1, true, 36), (2, true, 2), (3, true, 2), (4, true, 36), (5, true, 8), (7, true, 38), (8, true, 12), (9, true, 24), (10, true, 28), (11, true, 6), (12, true, 36), (13, true, 30), (14, true, 6), (15, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 12), (23, true, 30), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 6), (29, true, 36), (30, true, 2), (31, true, 42), (34, true, 2), (35, true, 2), (36, true, 2), (39, true, 6), (40, true, 36), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (54, true, 2), (57, true, 36), (58, true, 2), (59, true, 32), (60, true, 10), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 42), (67, true, 2), (68, true, 38), (70, true, 192), (71, true, 158), (74, true, 2), (75, true, 2), (77, true, 2), (81, true, 6), (82, true, 36), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 10), (94, true, 32), (96, true, 2), (98, true, 16), (99, true, 68), (103, true, 18), (104, true, 24), (105, true, 36), (106, true, 6), (107, true, 2), (108, true, 2), (109, true, 2), (110, true, 10), (111, true, 74), (114, true, 2), (115, true, 36), (116, true, 6), (117, true, 38), (118, true, 4), (119, true, 84), (121, true, 42), (125, true, 18), (126, true, 24), (127, true, 2), (129, true, 26), (131, true, 18), (132, true, 2), (134, true, 30), (136, true, 12), (137, true, 6), (139, true, 36), (140, true, 2), (141, true, 2), (142, true, 2), (143, true, 2), (144, true, 2), (145, true, 2), (146, true, 21), (148, true, 38), (149, true, 30), (150, true, 38), (151, true, 34), (152, true, 2), (153, true, 230), (157, true, 36), (158, false, 200)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse93_subset r hr


end ProofLab.Erdos1011N41
