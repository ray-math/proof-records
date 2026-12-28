import ProofLab.Erdos1011N41S9A5L7R247J149T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse6)
    (cert := [(0, true, 1), (2, true, 1), (3, true, 1), (5, true, 1), (6, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (18, true, 1), (19, true, 1), (21, true, 1), (34, true, 1), (36, true, 1), (37, true, 1), (39, true, 9), (41, true, 2), (45, true, 1), (46, true, 1), (52, true, 1), (54, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 2), (61, true, 2), (62, true, 4), (77, true, 1), (82, true, 1), (83, true, 1), (118, true, 1), (121, true, 1), (123, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse6)
    (cert := [(0, true, 26), (1, true, 14), (4, true, 27), (6, true, 9), (7, true, 24), (8, true, 6), (9, true, 23), (10, true, 20), (13, true, 4), (14, true, 3), (15, true, 1), (16, true, 1), (17, true, 3), (20, true, 3), (21, true, 19), (22, true, 19), (23, true, 3), (24, true, 4), (25, true, 3), (26, true, 5), (27, true, 1), (28, true, 4), (29, true, 4), (30, true, 1), (31, true, 1), (32, true, 6), (33, true, 1), (34, true, 18), (35, true, 18), (38, true, 18), (40, true, 18), (42, true, 12), (43, true, 1), (44, true, 1), (45, true, 7), (46, true, 11), (47, true, 4), (48, true, 22), (49, true, 27), (50, true, 22), (51, true, 2), (52, true, 16), (53, true, 2), (55, true, 3), (58, true, 1), (63, true, 18), (64, true, 1), (65, true, 1), (66, true, 3), (67, true, 4), (68, true, 3), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 5), (73, true, 5), (74, true, 3), (75, true, 3), (76, true, 3), (78, true, 9), (79, true, 25), (80, true, 26), (81, true, 27), (82, true, 24), (83, true, 18), (84, true, 3), (85, true, 4), (86, true, 1), (87, true, 3), (88, true, 4), (89, true, 3), (90, true, 5), (91, true, 5), (92, true, 1), (93, true, 1), (94, true, 4), (95, true, 2), (96, true, 3), (97, true, 1), (98, true, 1), (99, true, 1), (100, true, 3), (101, true, 4), (102, true, 3), (103, true, 2), (104, true, 2), (105, true, 2), (106, true, 5), (107, true, 5), (108, true, 3), (109, true, 3), (110, true, 3), (111, true, 3), (112, true, 3), (113, true, 3), (114, true, 2), (115, true, 1), (118, true, 38), (119, true, 71), (120, true, 12), (121, true, 18), (122, true, 18), (123, true, 18)])
    (bcert := [(1380, false, 3), (1381, false, 3), (1382, false, 3), (1384, false, 3), (1385, false, 2), (1396, false, 3), (1397, false, 1), (1398, false, 3), (1412, false, 3), (1414, false, 3), (1444, false, 3), (1446, false, 3), (1508, false, 3), (1509, false, 2), (1510, false, 3), (1512, false, 3), (1513, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
