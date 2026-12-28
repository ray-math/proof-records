import ProofLab.Erdos1011N41S10A5L9R983J597T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R983J597t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 983 597 3 ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 983 597 3 ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R983J597t3_sparse0)
    (cert := [(0, true, 36), (1, true, 5), (2, true, 36), (3, true, 12), (4, true, 28), (5, true, 12), (6, true, 20), (7, true, 12), (8, true, 14), (9, true, 13), (10, true, 13), (12, true, 16), (13, true, 23), (14, true, 8), (16, true, 2), (17, true, 6), (18, true, 13), (19, true, 4), (20, true, 6), (21, true, 10), (23, true, 13), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 13), (28, true, 13), (29, true, 13), (31, true, 10), (33, true, 26), (35, true, 13), (36, true, 56), (39, true, 14), (40, true, 13), (41, true, 6), (42, true, 23), (43, true, 7), (44, true, 9), (45, true, 2), (46, true, 22), (47, true, 2), (48, true, 6), (49, true, 6), (50, true, 6), (52, true, 14), (53, true, 68), (54, true, 148), (60, true, 8), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 8), (65, true, 26), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 10), (77, true, 10), (78, true, 10), (79, true, 14), (80, true, 14), (81, true, 14), (83, true, 14), (84, true, 6), (85, true, 6), (86, true, 4), (87, true, 2), (88, true, 14), (89, true, 14), (90, true, 14), (91, true, 14), (92, true, 14), (94, true, 14), (95, true, 13), (96, true, 36), (97, true, 28), (98, true, 36), (99, true, 2), (100, true, 36), (101, true, 36), (102, true, 28), (103, true, 12), (104, true, 2), (105, true, 6), (108, true, 8), (109, true, 2), (111, true, 8), (112, true, 8), (113, true, 6), (114, true, 6), (117, true, 2), (118, true, 2), (119, true, 2), (120, true, 8), (121, true, 8), (122, true, 8), (124, true, 8), (125, true, 8), (126, true, 8), (127, true, 8), (128, true, 8), (129, true, 8), (130, true, 8), (131, true, 8), (132, true, 8), (133, true, 8), (134, true, 6), (135, true, 8), (136, true, 2), (138, false, 68), (139, false, 148), (140, false, 56)])
    (bcert := [(1156, false, 8), (1157, false, 8), (1158, false, 8), (1160, false, 8), (1161, false, 8), (1284, false, 8), (1286, false, 8), (1412, false, 8), (1414, false, 8), (1668, false, 8), (1669, false, 8), (1670, false, 8), (1672, false, 8), (1673, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R983J597t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R983J597t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 983 597 3 ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 983 597 3 ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R983J597t3_sparse0)
    (cert := [(0, true, 244), (2, true, 244), (3, true, 84), (4, true, 198), (6, true, 130), (7, true, 84), (8, true, 114), (9, true, 99), (11, true, 34), (12, true, 115), (13, true, 182), (14, true, 46), (15, true, 28), (16, true, 8), (17, true, 38), (18, true, 99), (19, true, 2), (20, true, 84), (21, true, 30), (22, true, 84), (28, true, 59), (29, true, 192), (30, true, 2), (31, true, 84), (32, true, 2), (33, true, 130), (34, true, 21), (35, true, 99), (37, true, 84), (38, true, 46), (40, true, 99), (41, true, 56), (42, true, 189), (43, true, 71), (44, true, 37), (46, true, 198), (49, true, 28), (50, true, 28), (51, true, 46), (53, true, 758), (54, true, 1160), (55, true, 28), (56, true, 56), (57, true, 34), (58, true, 34), (59, true, 62), (60, true, 46), (61, true, 46), (62, true, 46), (63, true, 74), (64, true, 46), (65, true, 198), (66, true, 114), (67, true, 86), (68, true, 86), (69, true, 114), (70, true, 114), (73, true, 62), (76, true, 86), (77, true, 86), (78, true, 114), (79, true, 46), (80, true, 74), (81, true, 74), (82, true, 46), (84, true, 56), (85, true, 56), (86, true, 28), (87, true, 28), (88, true, 108), (89, true, 108), (90, true, 46), (91, true, 74), (92, true, 74), (93, true, 46), (95, true, 99), (96, true, 244), (97, true, 198), (98, true, 244), (100, true, 244), (101, true, 244), (102, true, 198), (103, true, 84), (106, true, 34), (107, true, 22), (108, true, 52), (109, true, 46), (110, true, 6), (111, true, 52), (112, true, 52), (113, true, 6), (114, true, 6), (115, true, 6), (116, true, 6), (117, true, 46), (118, true, 46), (119, true, 52), (120, true, 52), (121, true, 52), (122, true, 58), (123, true, 6), (124, true, 52), (125, true, 52), (126, true, 58), (127, true, 52), (128, true, 52), (129, true, 52), (130, true, 52), (131, true, 52), (132, true, 52), (133, true, 52), (135, true, 52), (136, true, 46), (137, true, 6), (138, false, 758), (139, false, 1160), (140, true, 84)])
    (bcert := [(134, false, 99), (260, false, 99), (268, false, 46), (270, false, 45), (1156, false, 52), (1157, false, 52), (1158, false, 52), (1160, false, 52), (1161, false, 52), (1284, false, 52), (1286, false, 52), (1412, false, 52), (1414, false, 52), (1668, false, 52), (1669, false, 52), (1670, false, 46), (1672, false, 52), (1673, false, 52)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R983J597t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
