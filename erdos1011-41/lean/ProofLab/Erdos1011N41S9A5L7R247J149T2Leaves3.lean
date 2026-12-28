import ProofLab.Erdos1011N41S9A5L7R247J149T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse3)
    (cert := [(0, true, 609), (1, true, 304), (2, true, 381), (3, true, 304), (4, true, 380), (5, true, 506), (6, true, 381), (7, true, 228), (8, true, 407), (9, true, 380), (10, true, 152), (11, true, 152), (12, true, 152), (13, true, 201), (14, true, 1), (15, true, 103), (18, true, 2560), (19, true, 229), (20, true, 76), (21, true, 153), (22, true, 153), (23, true, 76), (24, true, 305), (25, true, 76), (26, true, 4), (27, true, 152), (28, true, 19), (29, true, 432), (30, true, 24), (31, true, 308), (32, true, 152), (33, true, 102), (34, true, 354), (35, true, 95), (36, true, 1), (37, true, 303), (39, true, 152), (40, true, 381), (44, true, 304), (45, true, 308), (46, true, 632), (48, true, 456), (49, true, 304), (51, true, 308), (52, true, 19), (53, true, 95), (54, true, 19), (55, true, 304), (56, true, 19), (57, true, 95), (58, true, 19), (59, true, 27), (60, true, 76), (61, true, 225), (62, true, 225), (63, true, 76), (64, true, 103), (65, true, 76), (66, true, 152), (67, true, 506), (68, true, 533), (69, true, 533), (70, true, 430), (71, true, 304), (72, true, 274), (73, true, 153), (74, true, 153), (75, true, 19), (76, true, 95), (77, true, 19), (78, true, 95), (79, true, 19), (80, true, 19), (81, true, 95), (82, true, 19), (83, true, 27), (84, true, 76), (85, true, 225), (86, true, 225), (87, true, 76), (88, true, 103), (89, true, 76), (90, true, 198), (91, true, 72), (92, true, 4), (93, true, 99), (94, true, 23), (96, true, 103), (97, true, 76), (98, true, 4), (100, false, 2560), (101, true, 308), (102, true, 308), (103, true, 1244), (104, false, 381)])
    (bcert := [(1132, false, 76), (1133, false, 76), (1134, false, 76), (1164, false, 76), (1166, false, 76), (1196, false, 76), (1198, false, 76), (1260, false, 76), (1262, false, 76), (1292, false, 76), (1294, false, 76), (1380, false, 202), (1381, false, 202), (1382, false, 202), (1384, false, 202), (1385, false, 202), (1388, false, 4), (1390, false, 4), (1396, false, 202), (1397, false, 99), (1398, false, 103), (1400, false, 99), (1401, false, 99), (1412, false, 202), (1413, false, 103), (1414, false, 202), (1416, false, 103), (1417, false, 103), (1420, false, 4), (1422, false, 4), (1444, false, 202), (1446, false, 198), (1460, false, 103), (1508, false, 202), (1509, false, 126), (1510, false, 179), (1512, false, 126), (1513, false, 126), (1524, false, 23), (1525, false, 23), (1528, false, 23), (1529, false, 23), (1540, false, 179), (1541, false, 103), (1542, false, 179), (1544, false, 103), (1545, false, 103)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse3)
    (cert := [(0, true, 6), (1, true, 2), (2, true, 5), (3, true, 2), (5, true, 3), (6, true, 4), (8, true, 5), (9, true, 2), (10, true, 1), (11, true, 1), (12, true, 1), (15, true, 2), (16, true, 1), (17, true, 1), (18, true, 16), (19, true, 3), (21, true, 2), (22, true, 2), (24, true, 3), (27, true, 1), (30, true, 3), (31, true, 2), (32, true, 1), (34, true, 3), (35, true, 1), (36, true, 1), (38, true, 1), (39, true, 1), (41, true, 3), (42, true, 5), (43, true, 2), (44, true, 2), (45, true, 2), (47, true, 2), (48, true, 1), (50, true, 2), (51, true, 2), (55, true, 2), (56, true, 1), (57, true, 1), (58, true, 1), (61, true, 3), (62, true, 3), (66, true, 1), (67, true, 3), (68, true, 6), (69, true, 6), (70, true, 3), (71, true, 2), (72, true, 4), (73, true, 2), (74, true, 2), (76, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (85, true, 3), (86, true, 3), (90, true, 3), (91, true, 1), (95, true, 1), (96, true, 3), (100, false, 16), (101, true, 2), (102, true, 2), (103, true, 4), (104, true, 10)])
    (bcert := [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1260, false, 1), (1261, false, 1), (1262, false, 1), (1380, false, 3), (1381, false, 3), (1382, false, 3), (1384, false, 3), (1385, false, 3), (1396, false, 3), (1398, false, 3), (1412, false, 3), (1413, false, 2), (1414, false, 3), (1416, false, 2), (1417, false, 2), (1444, false, 3), (1446, false, 3), (1460, false, 3), (1462, false, 3), (1508, false, 3), (1509, false, 3), (1510, false, 3), (1512, false, 3), (1513, false, 3), (1540, false, 2), (1541, false, 2), (1542, false, 2), (1544, false, 2), (1545, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
