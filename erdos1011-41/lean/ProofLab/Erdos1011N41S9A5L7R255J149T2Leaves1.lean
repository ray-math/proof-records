import ProofLab.Erdos1011N41S9A5L7R255J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t2_sparse1)
    (cert := [(0, true, 1206), (3, true, 1320), (4, true, 750), (6, true, 420), (8, true, 420), (9, true, 720), (10, true, 750), (11, true, 450), (12, true, 990), (13, true, 990), (14, true, 2609), (16, true, 330), (17, true, 30), (18, true, 150), (19, true, 420), (20, true, 84), (25, true, 9958), (26, true, 570), (27, true, 330), (28, true, 570), (29, true, 570), (30, true, 330), (31, true, 900), (32, true, 330), (33, true, 1619), (36, true, 30), (37, true, 720), (38, true, 365), (39, true, 720), (40, true, 365), (42, true, 275), (43, true, 35), (45, true, 84), (46, true, 365), (47, true, 30), (49, true, 145), (50, true, 165), (51, true, 30), (53, true, 310), (54, true, 30), (56, true, 150), (58, true, 160), (59, true, 365), (61, true, 310), (63, true, 310), (65, true, 235), (67, true, 75), (72, true, 84), (73, true, 270), (75, true, 84), (76, true, 84), (77, true, 252), (78, true, 252), (79, true, 330), (80, true, 600), (81, true, 330), (82, true, 600), (85, true, 629), (86, true, 330), (87, true, 600), (88, true, 330), (89, true, 29), (92, true, 29), (93, true, 126), (95, true, 55), (96, true, 750), (97, true, 750), (98, true, 2339), (99, true, 1320), (100, true, 420), (101, true, 300), (102, true, 30), (103, true, 30), (104, true, 30), (105, true, 270), (106, true, 330), (107, true, 600), (108, true, 330), (109, true, 600), (110, true, 600), (111, true, 330), (112, true, 600), (113, true, 330), (114, true, 300), (115, true, 300), (116, true, 270), (117, true, 30), (118, false, 9958), (119, true, 720), (120, true, 720), (121, false, 1649)])
    (bcert := [(1380, false, 300), (1381, false, 300), (1382, false, 300), (1384, false, 300), (1385, false, 270), (1388, false, 300), (1389, false, 300), (1390, false, 300), (1396, false, 300), (1397, false, 30), (1412, false, 300), (1414, false, 300), (1420, false, 300), (1422, false, 300), (1444, false, 300), (1448, false, 30), (1460, false, 300), (1508, false, 300), (1509, false, 30), (1524, false, 300), (1525, false, 30), (1572, false, 300), (1588, false, 300)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t2_sparse1)
    (cert := [(1, true, 1), (2, true, 8), (5, true, 1), (6, true, 1), (7, true, 8), (13, true, 9), (15, true, 39), (21, true, 9), (22, true, 9), (23, true, 9), (24, true, 1), (34, true, 9), (35, true, 9), (38, true, 9), (40, true, 9), (41, true, 6), (44, true, 258), (45, true, 48), (46, true, 9), (48, true, 6), (52, true, 6), (55, true, 1), (56, true, 2), (57, true, 3), (59, true, 9), (60, true, 6), (62, true, 6), (64, true, 3), (66, true, 3), (68, true, 9), (69, true, 1), (70, true, 9), (71, true, 9), (72, true, 9), (74, true, 48), (76, true, 48), (77, true, 96), (83, true, 9), (84, true, 9), (85, true, 9), (90, true, 27), (91, true, 3), (94, true, 21), (100, true, 9), (121, true, 18), (122, false, 258)])
    (bcert := [(249, false, 20), (358, false, 18), (364, false, 18), (388, false, 18), (420, false, 18), (489, false, 11)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
