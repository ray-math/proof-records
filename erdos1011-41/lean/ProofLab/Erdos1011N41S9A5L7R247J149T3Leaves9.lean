import ProofLab.Erdos1011N41S9A5L7R247J149T3Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse9)
    (cert := [(1, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (14, true, 1), (15, true, 1), (20, true, 2), (21, true, 2), (36, true, 1), (37, true, 19), (40, true, 1), (41, true, 1), (43, true, 4), (47, true, 1), (49, true, 2), (51, true, 2), (54, true, 1), (55, true, 2), (56, true, 2), (57, true, 2), (59, true, 2), (60, true, 4), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 4), (66, true, 8), (69, true, 1), (71, true, 1), (78, true, 1), (79, true, 1), (81, true, 1), (85, true, 2), (86, true, 2), (114, true, 2), (117, false, 19)])
    (bcert := [(366, false, 3), (388, false, 1), (396, false, 2), (420, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse9)
    (cert := [(0, true, 938), (2, true, 767), (4, true, 502), (5, true, 1032), (7, true, 767), (8, true, 1032), (11, true, 333), (12, true, 160), (13, true, 70), (14, true, 333), (15, true, 333), (16, true, 136), (17, true, 230), (18, true, 28), (19, true, 40), (22, true, 298), (23, true, 68), (24, true, 298), (25, true, 44), (26, true, 114), (27, true, 2), (28, true, 138), (29, true, 204), (30, true, 896), (31, true, 964), (32, true, 68), (33, true, 136), (34, true, 204), (35, true, 802), (36, true, 333), (38, true, 964), (39, true, 162), (41, true, 999), (42, true, 298), (44, true, 333), (45, true, 162), (46, true, 230), (48, true, 530), (49, true, 469), (50, true, 230), (51, true, 666), (52, true, 333), (53, true, 530), (54, true, 401), (55, true, 272), (56, true, 1093), (57, true, 734), (58, true, 136), (59, true, 1032), (62, true, 230), (67, true, 666), (68, true, 230), (70, true, 230), (72, true, 298), (73, true, 122), (74, true, 14), (75, true, 68), (76, true, 136), (77, true, 136), (80, true, 333), (82, true, 802), (83, true, 870), (84, true, 1100), (85, true, 1100), (86, true, 666), (87, true, 162), (88, true, 68), (89, true, 68), (90, true, 136), (91, true, 68), (92, true, 136), (93, true, 68), (94, true, 68), (95, true, 68), (96, true, 68), (97, true, 136), (98, true, 68), (99, true, 68), (100, true, 68), (101, true, 136), (102, true, 136), (103, true, 68), (104, true, 136), (105, true, 136), (106, true, 68), (107, true, 68), (108, true, 68), (109, true, 68), (110, true, 68), (112, true, 1860), (113, true, 767), (114, true, 1032), (115, true, 298), (116, true, 802), (117, true, 964), (118, false, 598)])
    (bcert := [(1132, false, 68), (1133, false, 68), (1134, false, 68), (1164, false, 68), (1166, false, 68), (1196, false, 68), (1198, false, 68), (1260, false, 68), (1380, false, 68), (1381, false, 68), (1382, false, 68), (1384, false, 68), (1388, false, 68), (1396, false, 68), (1400, false, 68), (1412, false, 68), (1414, false, 68), (1444, false, 68), (1508, false, 68), (1510, false, 68), (1512, false, 68), (1516, false, 68), (1524, false, 68), (1528, false, 68), (1540, false, 68), (1542, false, 68)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
