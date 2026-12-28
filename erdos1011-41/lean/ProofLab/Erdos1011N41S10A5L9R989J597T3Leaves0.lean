import ProofLab.Erdos1011N41S10A5L9R989J597T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R989J597t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 989 597 3 ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 989 597 3 ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R989J597t3_sparse0)
    (cert := [(0, true, 24), (1, true, 3), (2, true, 1), (3, true, 5), (4, true, 8), (5, true, 6), (6, true, 16), (7, true, 6), (8, true, 14), (9, true, 6), (10, true, 10), (11, true, 8), (12, true, 8), (13, true, 11), (15, true, 13), (16, true, 4), (17, true, 4), (18, true, 6), (19, true, 8), (20, true, 2), (21, true, 6), (22, true, 6), (24, true, 8), (26, true, 7), (27, true, 8), (28, true, 9), (31, true, 1), (34, true, 16), (35, true, 8), (36, true, 16), (39, true, 8), (40, true, 8), (41, true, 13), (42, true, 6), (43, true, 5), (44, true, 4), (45, true, 2), (46, true, 14), (48, true, 2), (51, true, 8), (52, true, 100), (53, true, 59), (56, true, 6), (57, true, 8), (58, true, 8), (59, true, 6), (60, true, 6), (61, true, 16), (62, true, 6), (63, true, 8), (64, true, 8), (65, true, 6), (66, true, 6), (69, true, 6), (72, true, 1), (73, true, 1), (75, true, 6), (76, true, 8), (77, true, 10), (78, true, 8), (79, true, 8), (80, true, 4), (81, true, 9), (82, true, 2), (83, true, 2), (84, true, 4), (85, true, 9), (86, true, 8), (87, true, 10), (88, true, 8), (89, true, 8), (90, true, 8), (91, true, 23), (92, true, 16), (93, true, 24), (94, true, 16), (95, true, 24), (96, true, 24), (97, true, 16), (98, true, 6), (101, true, 4), (102, true, 7), (103, true, 2), (104, true, 6), (105, true, 1), (106, true, 4), (107, true, 4), (110, true, 2), (111, true, 2), (112, true, 2), (113, true, 6), (114, true, 6), (115, true, 6), (116, true, 6), (117, true, 1), (118, true, 1), (119, true, 6), (120, true, 4), (121, true, 4), (122, true, 4), (123, true, 5), (124, true, 5), (125, true, 4), (126, true, 4), (127, true, 4), (128, true, 5), (129, true, 2), (130, true, 7), (131, true, 4), (132, true, 1), (133, false, 100), (134, false, 59), (135, false, 16)])
    (bcert := [(1126, false, 2), (1134, false, 2), (1142, false, 2), (1156, false, 7), (1157, false, 7), (1158, false, 2), (1160, false, 7), (1161, false, 7), (1164, false, 7), (1165, false, 6), (1166, false, 2), (1190, false, 2), (1198, false, 2), (1254, false, 2), (1262, false, 2), (1284, false, 7), (1286, false, 2), (1292, false, 7), (1294, false, 2), (1382, false, 2), (1390, false, 2), (1412, false, 7), (1414, false, 2), (1420, false, 7), (1422, false, 2), (1638, false, 2), (1646, false, 2), (1654, false, 2), (1668, false, 7), (1669, false, 7), (1670, false, 1), (1672, false, 7), (1673, false, 7), (1676, false, 6), (1677, false, 6), (1678, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R989J597t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R989J597t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 989 597 3 ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 989 597 3 ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R989J597t3_sparse0)
    (cert := [(0, true, 36), (4, true, 6), (5, true, 12), (6, true, 36), (8, true, 12), (9, true, 12), (10, true, 18), (12, true, 15), (13, true, 27), (14, true, 5), (15, true, 13), (20, true, 12), (21, true, 6), (22, true, 6), (23, true, 12), (24, true, 15), (25, true, 2), (27, true, 15), (28, true, 11), (29, true, 2), (30, true, 2), (31, true, 10), (32, true, 9), (33, true, 3), (34, true, 18), (35, true, 15), (37, true, 12), (38, true, 6), (40, true, 15), (41, true, 23), (42, true, 15), (43, true, 7), (44, true, 6), (46, true, 30), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 6), (52, true, 152), (53, true, 68), (54, true, 8), (55, true, 8), (61, true, 30), (62, true, 18), (63, true, 18), (64, true, 18), (65, true, 18), (66, true, 18), (67, true, 2), (68, true, 2), (69, true, 18), (70, true, 2), (71, true, 2), (72, true, 10), (74, true, 10), (75, true, 18), (76, true, 6), (77, true, 6), (78, true, 6), (79, true, 6), (80, true, 6), (81, true, 14), (82, true, 4), (83, true, 2), (84, true, 6), (85, true, 14), (86, true, 6), (87, true, 6), (88, true, 6), (89, true, 6), (90, true, 15), (91, true, 36), (92, true, 36), (93, true, 36), (94, true, 36), (95, true, 36), (96, true, 36), (97, true, 36), (98, true, 12), (99, true, 6), (100, true, 2), (102, true, 8), (104, true, 16), (105, true, 8), (108, true, 8), (109, true, 8), (113, true, 16), (114, true, 16), (115, true, 16), (116, true, 16), (117, true, 8), (118, true, 8), (119, true, 16), (123, true, 8), (124, true, 8), (128, true, 8), (130, true, 8), (132, true, 8), (133, false, 152), (134, false, 68), (135, true, 12)])
    (bcert := [(110, false, 15), (230, false, 15), (262, false, 19), (1156, false, 8), (1157, false, 8), (1160, false, 8), (1161, false, 8), (1164, false, 8), (1284, false, 8), (1292, false, 8), (1412, false, 8), (1420, false, 8), (1668, false, 8), (1669, false, 8), (1672, false, 8), (1673, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R989J597t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
