import ProofLab.Erdos1011N41S9A5L7R247J149T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse2)
    (cert := [(0, true, 6), (1, true, 1), (3, true, 6), (5, true, 6), (7, true, 4), (8, true, 6), (9, true, 5), (10, true, 6), (11, true, 6), (12, true, 13), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 2), (23, true, 9), (24, true, 1), (25, true, 39), (27, true, 3), (29, true, 3), (30, true, 3), (31, true, 3), (33, true, 4), (34, true, 1), (35, true, 4), (36, true, 1), (38, true, 3), (39, true, 2), (40, true, 5), (42, true, 1), (43, true, 1), (46, true, 5), (47, true, 1), (48, true, 2), (49, true, 5), (50, true, 3), (51, true, 2), (53, true, 2), (55, true, 1), (56, true, 1), (59, true, 1), (61, true, 1), (66, true, 4), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 2), (74, true, 1), (75, true, 3), (76, true, 3), (77, true, 1), (78, true, 2), (79, true, 1), (80, true, 1), (82, true, 1), (83, true, 5), (84, true, 7), (85, true, 15), (86, true, 5), (87, true, 4), (88, true, 1), (89, true, 3), (90, true, 3), (91, true, 1), (92, true, 1), (93, true, 1), (94, true, 1), (95, true, 1), (96, true, 1), (97, true, 1), (98, true, 1), (99, true, 1), (100, true, 1), (101, true, 1), (102, true, 1), (103, true, 1), (104, true, 2), (105, true, 1), (106, true, 3), (107, true, 3), (108, true, 1), (109, true, 2), (110, true, 1), (111, true, 1), (112, true, 1), (113, true, 1), (114, true, 1), (115, true, 4), (117, false, 10), (118, false, 39), (119, true, 4), (120, true, 4), (121, true, 5)])
    (bcert := [(1380, false, 1), (1381, false, 1), (1382, false, 1), (1384, false, 1), (1396, false, 1), (1398, false, 1), (1400, false, 1), (1412, false, 1), (1414, false, 1), (1444, false, 1), (1446, false, 1), (1508, false, 1), (1509, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse2)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (6, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 4), (20, true, 2), (21, true, 2), (22, true, 2), (26, true, 2), (28, true, 2), (32, true, 30), (37, true, 2), (38, true, 2), (41, true, 6), (44, true, 2), (45, true, 2), (46, true, 2), (50, true, 2), (52, true, 2), (54, true, 6), (56, true, 2), (57, true, 2), (58, true, 2), (60, true, 6), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 12), (81, true, 3), (85, true, 4), (87, true, 2), (116, false, 2), (118, true, 2), (119, false, 30)])
    (bcert := [(366, false, 2), (428, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
