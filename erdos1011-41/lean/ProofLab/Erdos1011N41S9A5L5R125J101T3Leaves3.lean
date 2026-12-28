import ProofLab.Erdos1011N41S9A5L5R125J101T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(333, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(333, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse3)
    (cert := [(0, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (11, true, 4), (14, true, 10), (17, true, 10), (18, true, 4), (21, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 2), (28, true, 2), (29, true, 10), (30, true, 70), (33, true, 10), (34, true, 10), (36, true, 4), (38, true, 10), (39, true, 4), (42, true, 20), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 14), (52, true, 4), (53, true, 10), (54, true, 10), (55, true, 10), (57, true, 10), (58, true, 10), (59, true, 10), (61, true, 4), (62, true, 4), (63, true, 4), (65, true, 14), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 14), (75, true, 2), (76, true, 2), (77, true, 14), (79, true, 6), (80, true, 8), (81, true, 4), (82, true, 10), (83, true, 2), (84, true, 3), (85, true, 6), (86, true, 10), (87, true, 10), (88, true, 10), (89, true, 10), (127, false, 10), (128, true, 20), (129, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(333, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(333, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse3)
    (cert := [(0, true, 16), (1, true, 14), (3, true, 2), (4, true, 16), (5, true, 14), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (15, true, 8), (16, true, 6), (17, true, 14), (19, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (29, true, 14), (31, true, 14), (32, true, 4), (33, true, 10), (34, true, 12), (35, true, 2), (37, true, 2), (38, true, 12), (40, true, 12), (41, true, 6), (42, true, 26), (43, true, 2), (44, true, 2), (49, true, 14), (50, true, 2), (51, true, 2), (53, true, 14), (54, true, 14), (55, true, 10), (56, true, 4), (57, true, 14), (58, true, 16), (59, true, 10), (60, true, 2), (64, true, 14), (66, true, 2), (67, true, 2), (72, true, 14), (73, true, 2), (74, true, 2), (78, true, 14), (80, true, 14), (81, true, 14), (84, true, 7), (85, true, 18), (86, true, 18), (87, true, 16), (88, true, 16), (89, true, 18), (90, true, 14), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 2), (105, true, 2), (106, true, 2), (107, true, 2), (108, true, 2), (109, true, 2), (110, true, 2), (111, true, 2), (112, true, 2), (113, true, 2), (114, true, 2), (115, true, 2), (116, true, 2), (118, false, 2), (123, false, 2), (125, false, 2), (127, false, 12), (128, true, 44), (129, true, 14)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1256, false, 2), (1260, false, 2), (1268, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1316, false, 2), (1317, false, 2), (1348, false, 2), (1349, false, 2), (1380, false, 2), (1381, false, 2), (1384, false, 2), (1388, false, 2), (1396, false, 2), (1400, false, 2), (1412, false, 2), (1413, false, 2), (1444, false, 2), (1445, false, 2), (1476, false, 2), (1477, false, 2), (1508, false, 2), (1509, false, 2), (1512, false, 2), (1516, false, 2), (1524, false, 2), (1528, false, 2), (1540, false, 2), (1541, false, 2), (1572, false, 2), (1573, false, 2), (1604, false, 2), (1605, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
