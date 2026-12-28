import ProofLab.Erdos1011N41S9A5L7R247J149T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse5)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 1), (12, true, 2), (13, true, 1), (14, true, 1), (15, true, 1), (24, true, 5), (26, true, 3), (28, true, 2), (29, true, 1), (31, true, 3), (33, true, 2), (34, true, 1), (35, true, 4), (40, true, 3), (43, true, 2), (44, true, 1), (46, true, 2), (47, true, 1), (48, true, 2), (51, true, 2), (53, true, 2), (61, true, 1), (63, true, 2), (64, true, 2), (65, true, 3), (66, true, 2), (67, true, 2), (89, true, 2), (91, true, 5), (92, true, 2), (93, false, 3), (94, true, 2), (95, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse5)
    (cert := [(0, true, 1168), (3, true, 1045), (4, true, 732), (7, true, 732), (8, true, 609), (10, true, 408), (11, true, 961), (12, true, 844), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 204), (17, true, 176), (18, true, 56), (19, true, 204), (20, true, 120), (21, true, 232), (22, true, 232), (23, true, 112), (24, true, 2141), (25, true, 204), (26, true, 1501), (27, true, 204), (28, true, 792), (29, true, 3), (30, true, 384), (32, true, 411), (33, true, 600), (34, true, 3), (36, true, 838), (37, true, 661), (38, true, 731), (39, true, 373), (40, true, 38), (41, true, 12), (42, true, 6), (44, true, 3), (45, true, 40), (47, true, 411), (49, true, 6), (50, true, 40), (51, true, 792), (52, true, 40), (53, true, 408), (54, true, 12), (55, true, 244), (56, true, 132), (57, true, 40), (58, true, 132), (59, true, 132), (60, true, 40), (61, true, 3), (62, true, 201), (63, true, 732), (64, true, 936), (65, true, 2437), (66, true, 964), (67, true, 408), (68, true, 456), (69, true, 112), (70, true, 12), (71, true, 40), (72, true, 40), (73, true, 40), (74, true, 12), (75, true, 244), (76, true, 132), (77, true, 40), (78, true, 132), (79, true, 132), (80, true, 40), (81, true, 132), (82, true, 132), (83, true, 192), (84, true, 12), (85, true, 192), (86, true, 12), (87, true, 232), (88, true, 120), (89, true, 792), (90, true, 384), (91, true, 2141), (92, true, 600), (93, false, 1501), (94, true, 792), (95, true, 2230)])
    (bcert := [(1132, false, 324), (1133, false, 324), (1134, false, 324), (1164, false, 324), (1165, false, 120), (1166, false, 324), (1196, false, 324), (1198, false, 324), (1260, false, 324), (1261, false, 92), (1262, false, 204), (1292, false, 120), (1380, false, 324), (1381, false, 324), (1382, false, 324), (1384, false, 324), (1385, false, 324), (1388, false, 192), (1389, false, 192), (1390, false, 192), (1396, false, 324), (1397, false, 80), (1398, false, 12), (1400, false, 80), (1401, false, 80), (1412, false, 324), (1413, false, 312), (1414, false, 132), (1416, false, 312), (1417, false, 312), (1444, false, 324), (1446, false, 132), (1460, false, 204), (1462, false, 12), (1508, false, 324), (1509, false, 92), (1510, false, 204), (1512, false, 92), (1513, false, 92), (1516, false, 192), (1518, false, 72), (1524, false, 312), (1525, false, 80), (1528, false, 80), (1529, false, 80), (1540, false, 312), (1541, false, 80), (1544, false, 80), (1545, false, 80), (1572, false, 192), (1588, false, 192)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
