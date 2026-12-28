import ProofLab.Erdos1011N41S9A4L7R247J149T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R247J149t3_sparse1)
    (cert := [(0, true, 27), (1, true, 5), (4, true, 4), (5, true, 11), (6, true, 21), (8, true, 25), (9, true, 12), (11, true, 48), (12, true, 12), (13, true, 1), (15, true, 12), (16, true, 3), (17, true, 12), (18, true, 3), (19, true, 1), (20, true, 3), (22, true, 27), (23, true, 17), (24, true, 28), (25, true, 1), (27, true, 1), (29, true, 3), (30, true, 4), (32, true, 3), (34, true, 3), (35, true, 4), (36, true, 13), (38, true, 3), (40, true, 3), (41, true, 224), (44, true, 1), (45, true, 13), (46, true, 25), (47, true, 28), (48, true, 1), (49, true, 3), (50, true, 73), (52, true, 12), (53, true, 3), (54, true, 3), (55, true, 4), (56, true, 13), (58, true, 13), (59, true, 3), (60, true, 24), (61, true, 12), (62, true, 15), (64, true, 15), (65, true, 24), (66, true, 3), (67, true, 1), (68, true, 3), (69, true, 73), (72, true, 24), (73, true, 26), (74, true, 23), (75, true, 3), (76, true, 73), (79, true, 3), (80, true, 24), (81, true, 24), (82, true, 24), (83, true, 3), (84, true, 4), (86, true, 3), (87, true, 3), (88, true, 3), (89, true, 3), (91, true, 12), (92, true, 24), (93, true, 22), (96, true, 28), (97, true, 24), (98, true, 3), (99, true, 1), (125, true, 17), (127, false, 224)])
    (bcert := [(358, false, 12), (366, false, 18), (396, false, 58), (428, false, 54)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R247J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R247J149t3_sparse1)
    (cert := [(0, true, 400), (2, true, 225), (3, true, 144), (5, true, 454), (6, true, 30), (7, true, 225), (8, true, 288), (10, true, 76), (12, true, 117), (14, true, 54), (15, true, 117), (16, true, 30), (17, true, 117), (18, true, 90), (19, true, 54), (20, true, 30), (21, true, 6), (22, true, 234), (25, true, 60), (26, true, 6), (28, true, 60), (29, true, 30), (30, true, 60), (31, true, 30), (33, true, 30), (34, true, 84), (35, true, 258), (36, true, 294), (37, true, 42), (38, true, 42), (39, true, 36), (40, true, 90), (42, true, 316), (43, true, 117), (46, true, 213), (47, true, 138), (51, true, 234), (52, true, 117), (55, true, 48), (57, true, 138), (58, true, 213), (59, true, 36), (60, true, 234), (61, true, 168), (62, true, 153), (63, true, 90), (64, true, 108), (65, true, 234), (66, true, 48), (70, true, 76), (71, true, 158), (72, true, 234), (74, true, 54), (75, true, 36), (77, true, 76), (78, true, 158), (81, true, 234), (85, true, 48), (88, true, 36), (89, true, 42), (90, true, 48), (91, true, 117), (93, true, 400), (94, true, 160), (95, true, 448), (96, true, 448), (97, true, 234), (100, true, 48), (101, true, 30), (102, true, 54), (103, true, 30), (104, true, 30), (105, true, 90), (106, true, 30), (107, true, 42), (108, true, 78), (109, true, 48), (110, true, 36), (111, true, 48), (112, true, 54), (113, true, 36), (114, true, 48), (115, true, 36), (116, true, 42), (117, true, 48), (118, true, 42), (119, true, 48), (120, true, 6), (121, true, 36), (122, true, 6), (123, true, 48), (125, true, 552), (126, true, 51), (127, true, 316)])
    (bcert := [(1132, false, 6), (1133, false, 6), (1134, false, 6), (1164, false, 6), (1166, false, 6), (1196, false, 6), (1198, false, 6), (1260, false, 6), (1380, false, 48), (1381, false, 48), (1382, false, 48), (1384, false, 48), (1388, false, 6), (1390, false, 6), (1396, false, 48), (1400, false, 48), (1412, false, 48), (1413, false, 6), (1414, false, 48), (1420, false, 6), (1422, false, 6), (1444, false, 48), (1446, false, 42), (1508, false, 48), (1510, false, 6), (1512, false, 48), (1524, false, 48), (1528, false, 48), (1540, false, 6), (1542, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R247J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
