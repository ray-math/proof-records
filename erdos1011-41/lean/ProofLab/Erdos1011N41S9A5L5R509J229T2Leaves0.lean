import ProofLab.Erdos1011N41S9A5L5R509J229T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R509J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R509J229t2_sparse0)
    (cert := [(0, true, 12), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 13), (7, true, 9), (9, true, 4), (12, true, 4), (14, true, 4), (17, true, 74), (20, true, 4), (24, true, 4), (28, true, 4), (29, true, 2), (32, true, 14), (33, true, 8), (37, true, 8), (39, true, 12), (41, true, 8), (42, true, 14), (43, true, 13), (44, true, 1), (45, true, 9), (46, true, 5), (47, true, 70), (48, true, 1), (49, true, 1), (51, true, 5), (52, true, 4), (53, true, 5), (54, true, 1), (55, true, 1), (57, true, 5), (58, true, 4), (60, true, 3), (61, true, 2), (62, true, 8), (63, true, 1), (64, true, 1), (67, true, 5), (68, true, 4), (69, true, 5), (70, true, 1), (71, true, 1), (73, true, 5), (75, true, 4), (77, true, 5), (79, true, 8), (80, true, 1), (81, true, 1), (83, true, 5), (85, true, 4), (87, true, 5), (88, true, 3), (91, true, 5), (92, true, 1), (94, true, 1), (96, true, 5), (98, true, 4), (100, true, 5), (102, true, 1), (103, true, 7), (104, true, 8), (105, true, 8), (106, true, 1), (107, true, 5), (109, true, 8), (110, true, 14), (111, true, 14), (112, true, 14), (113, true, 14), (114, true, 14), (115, true, 14), (116, true, 14), (117, true, 14), (118, true, 8), (119, true, 4), (121, true, 1), (122, true, 1), (123, true, 1), (126, false, 70), (127, false, 74)])
    (bcert := [(108, false, 8), (110, false, 11), (116, false, 8), (118, false, 15), (356, false, 8), (358, false, 10), (364, false, 3), (366, false, 32), (372, false, 7), (374, false, 32), (1126, false, 1), (1134, false, 1), (1142, false, 1), (1158, false, 1), (1190, false, 1), (1222, false, 1), (1254, false, 1), (1286, false, 1), (1318, false, 1), (1350, false, 1), (1382, false, 1), (1390, false, 1), (1398, false, 1), (1414, false, 1), (1446, false, 1), (1478, false, 1), (1510, false, 1), (1542, false, 1), (1574, false, 1), (1606, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R509J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R509J229t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R509J229t2_sparse0)
    (cert := [(1, true, 25), (2, true, 25), (3, true, 25), (5, true, 75), (6, true, 27), (7, true, 28), (8, true, 3), (10, true, 2), (11, true, 3), (12, true, 2), (13, true, 3), (15, true, 2), (16, true, 3), (18, true, 135), (19, true, 2), (21, true, 3), (22, true, 6), (23, true, 2), (25, true, 3), (26, true, 104), (27, true, 2), (29, true, 30), (30, true, 10), (31, true, 30), (32, true, 30), (33, true, 25), (34, true, 25), (35, true, 22), (36, true, 17), (37, true, 14), (38, true, 52), (40, true, 50), (42, true, 30), (43, true, 27), (44, true, 3), (45, true, 28), (46, true, 2), (47, true, 275), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 3), (55, true, 3), (56, true, 3), (57, true, 2), (59, true, 2), (61, true, 2), (62, true, 50), (63, true, 3), (65, true, 3), (66, true, 3), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 3), (71, true, 3), (72, true, 3), (74, true, 2), (76, true, 2), (78, true, 2), (79, true, 50), (80, true, 3), (81, true, 3), (82, true, 3), (84, true, 2), (86, true, 2), (87, true, 2), (88, true, 14), (89, true, 23), (90, true, 13), (92, true, 3), (93, true, 2), (94, true, 1), (95, true, 3), (97, true, 2), (99, true, 2), (101, true, 2), (103, true, 50), (104, true, 50), (105, true, 50), (106, true, 3), (108, true, 2), (109, true, 50), (110, true, 30), (111, true, 20), (112, true, 30), (113, true, 30), (115, true, 30), (116, true, 36), (117, true, 134), (118, true, 25), (119, true, 2), (120, true, 3), (124, false, 6), (125, false, 104), (126, false, 275), (127, true, 135)])
    (bcert := [(108, false, 50), (110, false, 123), (116, false, 50), (118, false, 122), (356, false, 50), (358, false, 120), (364, false, 73), (366, false, 200), (372, false, 72), (374, false, 200)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R509J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
