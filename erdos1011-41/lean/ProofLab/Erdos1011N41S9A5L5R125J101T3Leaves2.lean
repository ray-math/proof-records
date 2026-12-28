import ProofLab.Erdos1011N41S9A5L5R125J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(333, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(460, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(333, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(460, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse2)
    (cert := [(0, true, 320), (1, true, 304), (2, true, 320), (3, true, 304), (4, true, 304), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 290), (12, true, 30), (13, true, 260), (14, true, 16), (15, true, 16), (16, true, 16), (17, true, 16), (18, true, 304), (19, true, 304), (20, true, 304), (21, true, 290), (22, true, 290), (23, true, 16), (25, true, 16), (26, true, 16), (27, true, 304), (31, true, 16), (32, true, 16), (33, true, 290), (34, true, 30), (35, true, 76), (36, true, 336), (37, true, 30), (38, true, 30), (39, true, 92), (40, true, 290), (41, true, 30), (42, true, 320), (43, true, 244), (44, true, 304), (45, true, 16), (46, true, 16), (47, true, 304), (48, true, 16), (49, true, 16), (50, true, 304), (51, true, 144), (52, true, 160), (53, true, 304), (54, true, 145), (55, true, 7), (56, true, 336), (57, true, 336), (58, true, 320), (59, true, 320), (60, true, 336), (61, true, 16), (62, true, 16), (63, true, 16), (64, true, 16), (65, true, 16), (66, true, 16), (67, true, 16), (68, true, 16), (69, true, 16), (70, true, 16), (71, true, 16), (72, true, 16), (73, true, 16), (74, true, 16), (75, true, 16), (76, true, 16), (77, true, 16), (78, true, 16), (79, true, 16), (80, true, 16), (81, true, 16), (82, true, 16), (83, true, 16), (84, true, 16), (85, true, 16), (86, true, 16), (88, false, 16), (93, false, 16), (95, false, 16), (99, true, 304), (101, true, 304)])
    (bcert := [(1252, false, 16), (1253, false, 16), (1256, false, 16), (1260, false, 16), (1268, false, 16), (1272, false, 16), (1284, false, 16), (1285, false, 16), (1316, false, 16), (1317, false, 16), (1348, false, 16), (1349, false, 16), (1380, false, 16), (1381, false, 16), (1384, false, 16), (1388, false, 16), (1396, false, 16), (1400, false, 16), (1412, false, 16), (1413, false, 16), (1444, false, 16), (1445, false, 16), (1476, false, 16), (1477, false, 16), (1508, false, 16), (1509, false, 16), (1512, false, 16), (1516, false, 16), (1524, false, 16), (1528, false, 16), (1540, false, 16), (1541, false, 16), (1572, false, 16), (1573, false, 16), (1604, false, 16), (1605, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(333, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(460, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(333, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(460, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse2)
    (cert := [(24, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (98, false, 1), (100, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
